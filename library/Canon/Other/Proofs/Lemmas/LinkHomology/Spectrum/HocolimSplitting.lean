import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.BasedCofibre
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimMap
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimWellPointed
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopy colimits of split sequences of diagrams

Let `D → E → Q` be strictly natural maps of homotopy coherent diagrams on a poset that split at
each object, and let the cells of `E` be radial. Homotopies defined on the homotopy colimit of
`D` extend to that of `E`, so the three homotopy colimits form a based cofibre sequence.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P]

/-- Strictly natural maps `D → E → Q` that split at each object: every point comes from `D` or
is the chosen lift of its image in `Q`. -/
structure Splitting (D E Q : HomotopyCoherentDiagram P) where
  /-- The inclusion. -/
  incl : Hom D E
  /-- The projection. -/
  proj : Hom E Q
  /-- The lift at an object. -/
  sect : ∀ x, C(Q.space x, E.space x)
  /-- The retraction at an object. -/
  retr : ∀ x, C(E.space x, D.space x)
  retr_incl : ∀ x p, retr x (incl.app x p) = p
  proj_incl : ∀ x p, proj.app x (incl.app x p) = Q.base x
  proj_sect : ∀ x q, proj.app x (sect x q) = q
  sect_base : ∀ x, sect x (Q.base x) = E.base x
  sect_proj : ∀ x y, y ∈ range (incl.app x) ∨ sect x (proj.app x y) = y

namespace Splitting

variable {D E Q : HomotopyCoherentDiagram P} (s : Splitting D E Q)

/-- The base point comes from `D`. -/
theorem base_mem_range (x : P) : E.base x ∈ range (s.incl.app x) :=
  ⟨D.base x, s.incl.app_base x⟩

/-- A point comes from `D` exactly when its lift is the base point. -/
theorem mem_range_iff {x : P} {y : E.space x} :
    y ∈ range (s.incl.app x) ↔ s.sect x (s.proj.app x y) = E.base x := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, rfl⟩
    rw [s.proj_incl, s.sect_base]
  · rcases s.sect_proj x y with hy | hy
    · exact hy
    · rw [← hy, h]
      exact s.base_mem_range x

/-- The retraction inverts the inclusion on its image. -/
theorem incl_retr {x : P} {y : E.space x} (hy : y ∈ range (s.incl.app x)) :
    s.incl.app x (s.retr x y) = y := by
  obtain ⟨p, rfl⟩ := hy
  rw [s.retr_incl]

variable (R : RadialCells E)

/-- The radius of the part of a cell outside the image of `D`. -/
def outerRadius (C : ChainBelow P) : C((Fin C.length → I) × E.space C.top, ℝ) :=
  ⟨fun z => R.radius C (z.1, s.sect _ (s.proj.app _ z.2)),
    (R.radius C).continuous.comp (continuous_fst.prodMk
      ((s.sect _).continuous.comp ((s.proj.app _).continuous.comp continuous_snd)))⟩

/-- On the boundary the outer radius is one. -/
theorem outerRadius_eq_one {C : ChainBelow P} {z : (Fin C.length → I) × E.space C.top}
    (h : z ∈ E.cellBoundary C (range (s.incl.app _))) : s.outerRadius R C z = 1 :=
  (R.radius_eq_one_iff C _).2 (h.imp_right s.mem_range_iff.1)

/-- Stretching by the inverse radius lands on the boundary. -/
theorem stretch_mem_boundary {C : ChainBelow P} {z : (Fin C.length → I) × E.space C.top}
    (h : 0 < s.outerRadius R C z) :
    R.stretch C ((s.outerRadius R C z)⁻¹, z) ∈ E.cellBoundary C (range (s.incl.app _)) := by
  by_cases h1 : s.outerRadius R C z = 1
  · rw [h1, inv_one, R.stretch_one]
    exact ((R.radius_eq_one_iff C _).1 h1).imp_right s.mem_range_iff.2
  · have hy : z.2 ∉ range (s.incl.app _) := fun hy => h1 (s.outerRadius_eq_one R (.inr hy))
    have hr : R.radius C z = s.outerRadius R C z :=
      congrArg (fun y => R.radius C (z.1, y)) ((s.sect_proj _ z.2).resolve_left hy).symm
    have hle : s.outerRadius R C z ≤ 1 := R.radius_le_one C _
    have key := R.radius_stretch C z _ ((one_le_inv₀ h).2 hle)
      (le_of_eq (by rw [hr, inv_mul_cancel₀ h.ne']))
    rw [hr, inv_mul_cancel₀ h.ne'] at key
    refine ((R.radius_eq_one_iff C _).1 key).imp_right fun hb => ?_
    obtain hb : _ = E.base C.top := hb
    exact hb ▸ s.base_mem_range C.top

variable {Z : Type} [TopologicalSpace Z] (h : C(D.Hocolim, C(I, Z))) (f₀ : C(E.Hocolim, Z))

/-- What the values on a cell of an extended homotopy satisfy. -/
structure IsExtension (C : ChainBelow P)
    (f : C((Fin C.length → I) × E.space C.top, C(I, Z))) : Prop where
  kept : ∀ z, z.2 ∈ range (s.incl.app _) → f z = h (D.cellClass C (z.1, s.retr _ z.2))
  start : ∀ z, f z 0 = f₀ (E.cellClass C z)

variable {h f₀}

/-- On the image of `D` the face values are those of the given homotopy. -/
theorem face_kept {Φ : CellFun E C(I, Z)} (C : ChainBelow P)
    (hlow : ∀ C', C'.length < C.length → s.IsExtension h f₀ C' (Φ C')) (i : Fin C.length)
    (e : Bool) (z : (Fin C.length → I) × E.space C.top) (hi : z.1 i = if e then 1 else 0)
    (hy : z.2 ∈ range (s.incl.app _)) :
    face Φ C.top C.length C.2.2 i e z = h (D.cellClass C (z.1, s.retr _ z.2)) := by
  obtain ⟨t, y⟩ := z
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨x, N, c, h₁, h₂⟩ := C
  change Fin N at i
  simp only [s.retr_incl]
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hi
  · refine ((hlow _ (Nat.sub_lt i.pos (Nat.succ_pos _))).kept (_, _)
      ⟨_, (s.incl.natural _ _ p).symm⟩).trans ?_
    refine congrArg h (Eq.trans ?_
      (Quot.sound (.inr (.inl ⟨⟨x, N, c, h₁, h₂⟩, i, t, p, hi, rfl, rfl⟩))).symm)
    refine congrArg (fun q => D.cellClass (ChainBelow.drop ⟨x, N, c, h₁, h₂⟩ i) (_, q)) ?_
    exact (congrArg (s.retr _) (s.incl.natural _ _ p)).trans (s.retr_incl _ _)
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel i.pos).symm⟩
    refine (face_true x c h₁ h₂ i _).trans
      (((hlow (ChainBelow.removeNth c h₁ h₂ i) (Nat.lt_succ_self m)).kept (_, _) ⟨p, rfl⟩).trans ?_)
    refine congrArg h (Eq.trans ?_
      (Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩)).symm)
    exact congrArg (fun q => D.cellClass (ChainBelow.removeNth c h₁ h₂ i) (_, q)) (s.retr_incl x p)

include R in
/-- The values on the cells of the next length: a cell times the interval retracts onto its
bottom with its boundary and the image of `D` times the interval. -/
theorem exists_extension_step (hh : ∀ p, h p 0 = f₀ (s.incl.hocolimMap p)) {Φ : CellFun E C(I, Z)}
    (C : ChainBelow P) (hΦ : IsGluedBelow Φ C.length)
    (hlow : ∀ C', C'.length < C.length → s.IsExtension h f₀ C' (Φ C')) :
    ∃ f : C((Fin C.length → I) × E.space C.top, C(I, Z)),
      (∀ i e z, z.1 i = (if e then 1 else 0) → f z = face Φ C.top C.length C.2.2 i e z) ∧
        s.IsExtension h f₀ C f := by
  have hA : IsClosed (range (s.incl.app C.top)) := by
    have : range (s.incl.app C.top) =
        (fun y => s.sect _ (s.proj.app _ y)) ⁻¹' {E.base C.top} := ext fun y => s.mem_range_iff
    rw [this]
    exact (R.isClosed_base C.top).preimage
      ((s.sect _).continuous.comp (s.proj.app _).continuous)
  obtain ⟨g, hgA, hgF⟩ := hΦ.exists_boundary C rfl hA
    ⟨fun z => h (D.cellClass C (z.1, s.retr _ z.2)),
      h.continuous.comp ((D.cellClass C).continuous.comp
        (continuous_fst.prodMk ((s.retr _).continuous.comp continuous_snd)))⟩
    fun i e z => s.face_kept C hlow i e z
  let X := (Fin C.length → I) × E.space C.top
  let K : Set X := E.cellBoundary C (range (s.incl.app C.top))
  let ρ := s.outerRadius R C
  let str := R.stretch C
  have hg0 : ∀ w : K, g w 0 = f₀ (E.cellClass C w.1) := by
    rintro ⟨z, ⟨i, hz⟩ | hy⟩
    · obtain ⟨e, he⟩ : ∃ e : Bool, z.1 i = if e then 1 else 0 :=
        hz.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      obtain ⟨C', z', hlen, hval, hcls⟩ := exists_face_eq Φ C i e he
      refine (DFunLike.congr_fun ((hgF i e _ he).trans hval) 0).trans ?_
      rw [hcls]
      exact (hlow C' hlen).start z'
    · refine (DFunLike.congr_fun (hgA _ hy) 0).trans ?_
      show h _ 0 = _
      rw [hh, Hom.hocolimMap_cellClass, s.incl_retr hy]
  let U : Set X := {z | 0 < ρ z}
  let π : U → K := fun z => ⟨str ((ρ z.1)⁻¹, z.1), s.stretch_mem_boundary R z.2⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk
      (str.continuous.comp (Continuous.prodMk ?_ continuous_subtype_val)) _
    exact (ρ.continuous.comp continuous_subtype_val).inv₀ fun z => z.2.ne'
  have hpos : ∀ (z : X) (u : I), 2 - (u : ℝ) ≤ 2 * ρ z → z ∈ U := fun z u hu => by
    show 0 < ρ z
    linarith [u.2.2]
  let time : X × I → I := fun q => projIcc 0 1 zero_le_one (2 - (2 - (q.2 : ℝ)) * (ρ q.1)⁻¹)
  let F : X × I → Z := fun q =>
    if hq : 2 * ρ q.1 ≤ 2 - (q.2 : ℝ) then f₀ (E.cellClass C (str (2 / (2 - (q.2 : ℝ)), q.1)))
    else g (π ⟨q.1, hpos _ _ (le_of_not_ge hq)⟩) (time q)
  have hedge : ∀ (z : X) (u : I) (hz : z ∈ U), 2 * ρ z = 2 - (u : ℝ) →
      f₀ (E.cellClass C (str (2 / (2 - (u : ℝ)), z))) = g (π ⟨z, hz⟩) (time (z, u)) := by
    intro z u hz he
    have h1 : 2 / (2 - (u : ℝ)) = (ρ z)⁻¹ := by rw [← he]; field_simp
    have h2 : time (z, u) = 0 := by
      show projIcc 0 1 zero_le_one (2 - (2 - (u : ℝ)) * (ρ z)⁻¹) = 0
      rw [← he, mul_assoc, mul_inv_cancel₀ (show (ρ z : ℝ) ≠ 0 from ne_of_gt hz), mul_one, sub_self]
      exact projIcc_left _
    rw [h1, h2]
    exact (hg0 (π ⟨z, hz⟩)).symm
  have hFc : Continuous F := by
    have hl : Continuous fun q : X × I => 2 * ρ q.1 :=
      continuous_const.mul (ρ.continuous.comp continuous_fst)
    have hr : Continuous fun q : X × I => 2 - (q.2 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    rw [← continuousOn_univ, ← show {q : X × I | 2 * ρ q.1 ≤ 2 - (q.2 : ℝ)} ∪
      {q | 2 - (q.2 : ℝ) ≤ 2 * ρ q.1} = univ from eq_univ_of_forall fun q => le_total (2 * ρ q.1) _]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hl hr) (isClosed_le hr hl)
    · have hμ : Continuous fun q : X × I => 2 / (2 - (q.2 : ℝ)) :=
        continuous_const.div hr fun q => by linarith [q.2.2.2]
      exact (f₀.continuous.comp ((E.cellClass C).continuous.comp
        (str.continuous.comp (hμ.prodMk continuous_fst)))).continuousOn.congr fun q hq => dif_pos hq
    · rw [continuousOn_iff_continuous_domRestrict]
      let S : Set (X × I) := {q | 2 - (q.2 : ℝ) ≤ 2 * ρ q.1}
      have ht : Continuous fun q : S => time q.1 :=
        continuous_projIcc.comp (continuous_const.sub ((hr.comp continuous_subtype_val).mul
          (((ρ.continuous.comp continuous_fst).comp continuous_subtype_val).inv₀
            fun q => (hpos _ _ q.2).ne')))
      have h2 : Continuous fun q : S => g (π ⟨q.1.1, hpos _ _ q.2⟩) (time q.1) :=
        (g.continuous.comp (hπc.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).eval ht
      refine h2.congr fun q => ?_
      show _ = F q.1
      by_cases hq : 2 * ρ q.1.1 ≤ 2 - (q.1.2 : ℝ)
      · rw [show F q.1 = _ from dif_pos hq]
        exact (hedge _ _ (hpos _ _ q.2) (le_antisymm hq q.2)).symm
      · exact (show F q.1 = _ from dif_neg hq).symm
  let f : C(X, C(I, Z)) := ContinuousMap.curry ⟨F, hFc⟩
  have hzero : ∀ z, f z 0 = f₀ (E.cellClass C z) := fun z => by
    show F (z, 0) = _
    have hle : ρ z ≤ 1 := R.radius_le_one C _
    rw [show F (z, 0) = _ from dif_pos (show 2 * ρ z ≤ 2 - ((0 : I) : ℝ) by
      rw [Set.Icc.coe_zero]; linarith)]
    rw [Set.Icc.coe_zero, sub_zero, div_self two_ne_zero, R.stretch_one]
  have hfix : ∀ w : K, f w.1 = g w := fun w => by
    have h1 : ρ w.1 = 1 := s.outerRadius_eq_one R w.2
    refine ContinuousMap.ext fun u => ?_
    show F (w.1, u) = _
    by_cases hq : 2 * ρ w.1 ≤ 2 - (u : ℝ)
    · obtain rfl : u = 0 :=
        Subtype.ext (show (u : ℝ) = 0 from le_antisymm (by rw [h1] at hq; linarith) u.2.1)
      exact (hzero w.1).trans (hg0 w).symm
    · rw [show F (w.1, u) = _ from dif_neg hq]
      congr 1
      · refine congrArg g (Subtype.ext ?_)
        show str ((ρ w.1)⁻¹, w.1) = w.1
        rw [h1, inv_one]
        exact R.stretch_one C _
      · show projIcc 0 1 zero_le_one (2 - (2 - (u : ℝ)) * (ρ w.1)⁻¹) = u
        rw [h1, inv_one, mul_one, sub_sub_cancel]
        exact projIcc_val _ u
  exact ⟨f, fun i e z hz => (hfix ⟨z, mem_cellBoundary_face hz⟩).trans (hgF i e ⟨z, _⟩ hz),
    fun z hy => (hfix ⟨z, .inr hy⟩).trans (hgA ⟨z, .inr hy⟩ hy), hzero⟩

include R in
/-- A homotopy on the homotopy colimit of `D` that starts at the restriction of a map extends to
a homotopy of that map. -/
theorem exists_homotopy_extension (h : C(D.Hocolim, C(I, Z))) (f₀ : C(E.Hocolim, Z))
    (hh : ∀ p, h p 0 = f₀ (s.incl.hocolimMap p)) :
    ∃ ψ : C(E.Hocolim, C(I, Z)),
      (∀ p, ψ (s.incl.hocolimMap p) = h p) ∧ ∀ x, ψ x 0 = f₀ x := by
  obtain ⟨Φ, hglue, hΦ⟩ := exists_glued (fun _ C f => s.IsExtension h f₀ C f)
    (fun _ _ _ _ _ hf => hf) (fun _ C hΨ hlow => s.exists_extension_step R hh C hΨ hlow)
    (h (Hocolim.basePoint D))
  have hbase : ∀ C t, Φ C (t, E.base C.top) = h (Hocolim.basePoint D) := fun C t => by
    rw [(hΦ C).kept _ (s.base_mem_range _), ← s.incl.app_base, s.retr_incl, cellClass_base]
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_lift hglue _ hbase
  refine ⟨ψ, congrFun (ext_cellClass (fun C z => ?_) hψ₀), fun x => congrFun (ext_cellClass
    (f := fun x => ψ x 0) (g := f₀) (fun C z => ?_) ?_) x⟩
  · show ψ (s.incl.hocolimMap (D.cellClass C z)) = h (D.cellClass C z)
    rw [Hom.hocolimMap_cellClass, hψ, (hΦ C).kept _ ⟨z.2, rfl⟩, s.retr_incl]
  · show ψ (E.cellClass C z) 0 = _
    rw [hψ, (hΦ C).start]
  · show ψ (Hocolim.basePoint E) 0 = _
    rw [hψ₀, hh]
    rfl

/-- A map that is constant on the image of `D` factors through the projection. -/
theorem exists_descent {V : Type} [TopologicalSpace V] (φ : C(E.Hocolim, V)) (v₀ : V)
    (hφ : ∀ p, φ (s.incl.hocolimMap p) = v₀) :
    ∃ φ' : C(Q.Hocolim, V), ∀ x, φ' (s.proj.hocolimMap x) = φ x := by
  have key : ∀ (C : ChainBelow P) (t : Fin C.length → I) (y : E.space C.top),
      φ (E.cellClass C (t, s.sect _ (s.proj.app _ y))) = φ (E.cellClass C (t, y)) := by
    intro C t y
    rcases s.sect_proj _ y with ⟨p, rfl⟩ | hy
    · rw [s.proj_incl, s.sect_base, cellClass_base]
      exact (hφ (Hocolim.basePoint D)).trans (hφ (D.cellClass C (t, p))).symm
    · rw [hy]
  let Φ : CellFun Q V := fun C =>
    ⟨fun z => φ (E.cellClass C (z.1, s.sect _ z.2)),
      φ.continuous.comp ((E.cellClass C).continuous.comp
        (continuous_fst.prodMk ((s.sect _).continuous.comp continuous_snd)))⟩
  have hglue : ∀ M, IsGluedBelow Φ M := fun M => by
    refine ⟨fun x m c h₁ h₂ i t y _ ht => congrArg φ
      (Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, s.sect _ y, ht, rfl, rfl⟩)), fun C i t y _ ht => ?_⟩
    refine Eq.trans ?_ (congrArg (fun q => φ (E.cellClass (C.drop i) (_, s.sect _ q)))
      ((congrArg (fun q => Q.map (C.isChainBetween_take i) (_, q)) (s.proj_sect _ y)).symm.trans
        (s.proj.natural _ _ _)).symm)
    refine Eq.trans ?_ (key _ _ _).symm
    exact congrArg φ (Quot.sound (.inr (.inl ⟨C, i, t, s.sect _ y, ht, rfl, rfl⟩)))
  obtain ⟨φ', hφ', hφ₀⟩ := exists_lift hglue v₀ fun C t => by
    show φ (E.cellClass C (t, s.sect _ (Q.base _))) = v₀
    rw [s.sect_base, cellClass_base]
    exact hφ (Hocolim.basePoint D)
  refine ⟨φ', congrFun (ext_cellClass (fun C z => ?_) ?_)⟩
  · show φ' (s.proj.hocolimMap (E.cellClass C z)) = _
    rw [Hom.hocolimMap_cellClass, hφ']
    exact key C z.1 z.2
  · show φ' (Hocolim.basePoint Q) = _
    rw [hφ₀]
    exact (hφ (Hocolim.basePoint D)).symm

/-- Every point of the homotopy colimit of `Q` is the image of one of that of `E`. -/
theorem proj_surjective : Function.Surjective s.proj.hocolimMap := by
  intro x
  induction x using Quot.ind with
  | mk w =>
    rcases w with ⟨C, z⟩ | u
    · refine ⟨E.cellClass C (z.1, s.sect _ z.2), ?_⟩
      rw [Hom.hocolimMap_cellClass, s.proj_sect]
      rfl
    · exact ⟨Hocolim.basePoint E, rfl⟩

/-- The composite of inclusion and projection is constant. -/
theorem proj_hocolimMap_incl (p : D.Hocolim) :
    s.proj.hocolimMap (s.incl.hocolimMap p) = Hocolim.basePoint Q :=
  congrFun (ext_cellClass (f := fun p => s.proj.hocolimMap (s.incl.hocolimMap p))
    (g := fun _ => Hocolim.basePoint Q) (fun C z => by
      show s.proj.hocolimMap (s.incl.hocolimMap (D.cellClass C z)) = _
      rw [Hom.hocolimMap_cellClass, Hom.hocolimMap_cellClass, s.proj_incl, cellClass_base]) rfl) p

include R in
/-- The homotopy colimits of a splitting form a cofibre sequence. -/
theorem isCofibreSequence :
    IsCofibreSequence s.incl.hocolimMap s.proj.hocolimMap (Hocolim.basePoint D)
      (Hocolim.basePoint E) (Hocolim.basePoint Q) where
  incl_base := rfl
  proj_base := rfl
  proj_incl := s.proj_hocolimMap_incl
  surjective := s.proj_surjective
  exists_factor f hf := by
    obtain ⟨g, hg⟩ := s.exists_descent f (f (Hocolim.basePoint E)) hf
    exact ⟨g, ContinuousMap.ext hg⟩
  exists_extension f H h₀ _ := by
    obtain ⟨G, hG, hG₀⟩ := s.exists_homotopy_extension R H f h₀
    exact ⟨G, hG₀, hG⟩

end Splitting

end HomotopyCoherentDiagram

end Canon.LinkHomology

end
