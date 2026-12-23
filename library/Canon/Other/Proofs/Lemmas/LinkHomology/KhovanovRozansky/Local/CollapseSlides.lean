import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Collapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sliding

/-!
# Marks go on sliding along collapses

Along a collapse the chain maps are carried by one inclusion and one projection for each of the two
markings, the projection semilinear along the retraction of the marks. The carried maps are chain
maps that induce the same, null exactly when the maps are, and they keep products: where a
polynomial slides along a map up to null maps its retraction slides along the carried map, and
where a map back composed with a map is a polynomial up to null maps the carried composite is its
retraction. Both carriers keep the chains of the inside.

## Main definitions

* `LinkMarking.Carrier`, `DiagramMatching.IsCarriage`, `DiagramMatching.IsInsideCarrier`.

## Main results

* `DiagramMatching.Collapse.exists_isCarriage`;
* `DiagramMatching.IsCarriage.slides`, `DiagramMatching.IsCarriage.comp_sub_scale`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace LinkMarking

/-- Chains of a coarser marking included among those of a finer and projected back, the projection
semilinear along a retraction of the marks. -/
structure Carrier (μ ν : LinkMarking D) where
  /-- The retraction of the marks. -/
  retract : ν.InternalMark → μ.InternalMark
  /-- The inclusion. -/
  incl : μ.Chain →ₗ[ℚ] ν.Chain
  /-- The projection. -/
  proj : ν.Chain →ₗ[ℚ] μ.Chain
  proj_smul : ∀ (P : ν.Ring) (v : ν.Chain), proj (P • v) = rename retract P • proj v
  proj_incl : ∀ u, proj (incl u) = u

namespace Carrier

variable {κ μ ν : LinkMarking D} {μ' ν' : LinkMarking D'}

/-- A map of the finer chains carried to the coarser. -/
abbrev carry (a : Carrier μ ν) (b : Carrier μ' ν') (f : ν.Chain →ₗ[ℚ] ν'.Chain) :
    μ.Chain →ₗ[ℚ] μ'.Chain :=
  b.proj ∘ₗ f ∘ₗ a.incl

/-- Nothing carried. -/
def refl (μ : LinkMarking D) : Carrier μ μ where
  retract := id
  incl := LinearMap.id
  proj := LinearMap.id
  proj_smul P v := by
    rw [rename_id_apply]
    rfl
  proj_incl _ := rfl

/-- Two steps carried in one. -/
def trans (a : Carrier κ μ) (a' : Carrier μ ν) : Carrier κ ν where
  retract := a.retract ∘ a'.retract
  incl := a'.incl ∘ₗ a.incl
  proj := a.proj ∘ₗ a'.proj
  proj_smul P v := by
    rw [LinearMap.comp_apply, a'.proj_smul, a.proj_smul, rename_rename]
    rfl
  proj_incl u := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, a'.proj_incl, a.proj_incl]

/-- The projection and inclusion of a refinement with an inclusion that the projection undoes. -/
def ofRefinement (R : μ.Refinement ν) (I : μ.Chain →ₗ[ℚ] ν.Chain)
    (hI : ∀ u, R.project (I u) = u) : Carrier μ ν where
  retract := R.retract
  incl := I
  proj := R.project
  proj_smul := R.project_smul
  proj_incl := hI

/-- A renaming as a carrier. -/
def ofRelabelling (R : Marking.Relabelling ν μ) : Carrier μ ν where
  retract := R.mark
  incl := (renameChains R).symm.toLinearMap
  proj := (renameChains R).toLinearMap
  proj_smul := renameChains_smul R
  proj_incl := (renameChains R).apply_symm_apply

end Carrier

end LinkMarking

namespace DiagramMatching

variable {n : ℕ} {p p' : ZMod 2} {q q' d : ℤ} {L₁ L₀ L : DiagramMatching D D'}

/-- The maps carried from `L` to `L₀` are chain maps, null and inducing as before, and keep
products with polynomials and with maps back. -/
structure IsCarriage (n : ℕ) {L₀ L : DiagramMatching D D'}
    (a : LinkMarking.Carrier L₀.marking L.marking)
    (b : LinkMarking.Carrier L₀.marking' L.marking') : Prop where
  isChainMap : ∀ {p q f}, L.IsChainMap n p q f → L₀.IsChainMap n p q (a.carry b f)
  isNullHomotopic : ∀ {p q f}, L.IsNullHomotopic n p q f → L₀.IsNullHomotopic n p q (a.carry b f)
  isNullHomotopic_of_carry : ∀ {p q f}, L.IsChainMap n p q f →
    L₀.IsNullHomotopic n p q (a.carry b f) → L.IsNullHomotopic n p q f
  induces : ∀ {p q f}, L.IsChainMap n p q f → resolutionParity D + p = resolutionParity D' →
    ∀ φ, L.Induces n q f φ → L₀.Induces n q (a.carry b f) φ
  isNullHomotopic_source : ∀ {p q f}, L.source.IsNullHomotopic n p q f →
    L₀.source.IsNullHomotopic n p q (a.carry a f)
  carry_scale : ∀ {p q d f} {P : L.marking.Ring}, L.IsChainMap n p q f → HasTotalDegree P d →
    L₀.IsNullHomotopic n p (q + d)
      (a.carry b f ∘ₗ LinkMarking.scale L₀.marking (rename a.retract P) -
        a.carry b (f ∘ₗ LinkMarking.scale L.marking P))
  carry_comp : ∀ {p q p' q' f f'}, L.IsChainMap n p q f → L.symm.IsChainMap n p' q' f' →
    L₀.source.IsNullHomotopic n (p + p') (q + q')
      (b.carry a f' ∘ₗ a.carry b f - a.carry a (f' ∘ₗ f))

namespace IsCarriage

variable {a : LinkMarking.Carrier L₀.marking L.marking}
  {b : LinkMarking.Carrier L₀.marking' L.marking'}
  {a₁ : LinkMarking.Carrier L₁.marking L₀.marking}
  {b₁ : LinkMarking.Carrier L₁.marking' L₀.marking'}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {f' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}

/-- A carried map induces what the map induces and nothing else. -/
theorem induces_iff (h : IsCarriage n a b) (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {φ : GradedMap n D D'} :
    L₀.Induces n q (a.carry b f) φ ↔ L.Induces n q f φ := by
  refine ⟨fun hφ => ?_, h.induces hf hp φ⟩
  obtain ⟨ψ, hψ⟩ := hf.exists_induces hp
  exact (h.induces hf hp ψ hψ).eq hφ (h.isChainMap hf) hp ▸ hψ

/-- **Marks go on sliding.** -/
theorem slides (h : IsCarriage n a b) (hf : L.IsChainMap n p q f) {P : L.marking.Ring}
    (hP : HasTotalDegree P d) {P' : L.marking'.Ring}
    (hnull : L.IsNullHomotopic n p (q + d)
      (LinkMarking.scale L.marking' P' ∘ₗ f - f ∘ₗ LinkMarking.scale L.marking P)) :
    L₀.IsNullHomotopic n p (q + d)
      (LinkMarking.scale L₀.marking' (rename b.retract P') ∘ₗ a.carry b f -
        a.carry b f ∘ₗ LinkMarking.scale L₀.marking (rename a.retract P)) := by
  have t := (h.isNullHomotopic hnull).sub (h.carry_scale hf hP)
  refine (congrArg (L₀.IsNullHomotopic n p (q + d)) (LinearMap.ext fun u => ?_)).mp t
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinkMarking.scale,
    DistribSMul.toLinearMap_apply, map_sub, b.proj_smul]
  abel

/-- **A map back composed with a map is carried to the retraction of the polynomial.** -/
theorem comp_sub_scale (h : IsCarriage n a b) (hf : L.IsChainMap n p q f)
    (hf' : L.symm.IsChainMap n p' q' f') {Q : L.marking.Ring}
    (hnull : L.source.IsNullHomotopic n (p + p') (q + q')
      (f' ∘ₗ f - LinkMarking.scale L.marking Q)) :
    L₀.source.IsNullHomotopic n (p + p') (q + q')
      (b.carry a f' ∘ₗ a.carry b f - LinkMarking.scale L₀.marking (rename a.retract Q)) := by
  have t := (h.isNullHomotopic_source hnull).add (h.carry_comp hf hf')
  refine (congrArg (L₀.source.IsNullHomotopic n (p + p') (q + q'))
    (LinearMap.ext fun v => ?_)).mp t
  let u : L₀.marking.Chain := v
  show a.proj (f' (f (a.incl u)) - Q • a.incl u) +
      (a.proj (f' (b.incl (b.proj (f (a.incl u))))) - a.proj (f' (f (a.incl u)))) =
    a.proj (f' (b.incl (b.proj (f (a.incl u))))) - rename a.retract Q • u
  rw [map_sub, a.proj_smul, a.proj_incl]
  abel

/-- Carriages compose. -/
theorem trans (h₁ : IsCarriage n a₁ b₁) (h : IsCarriage n a b)
    (h' : IsCarriage (L₀ := L₀.symm) (L := L.symm) n b a) :
    IsCarriage n (a₁.trans a) (b₁.trans b) where
  isChainMap hf := h₁.isChainMap (h.isChainMap hf)
  isNullHomotopic hf := h₁.isNullHomotopic (h.isNullHomotopic hf)
  isNullHomotopic_of_carry hf hg :=
    h.isNullHomotopic_of_carry hf (h₁.isNullHomotopic_of_carry (h.isChainMap hf) hg)
  induces hf hp φ hφ := h₁.induces (h.isChainMap hf) hp φ (h.induces hf hp φ hφ)
  isNullHomotopic_source hf := h₁.isNullHomotopic_source (h.isNullHomotopic_source hf)
  carry_scale {p q d f P} hf hP := by
    have t := (h₁.carry_scale (P := rename a.retract P) (h.isChainMap hf)
      (hP.map_algHom _ fun i => by rw [rename_X]; exact hasTotalDegree_X _)).add
      (h₁.isNullHomotopic (h.carry_scale hf hP))
    refine (congrArg (L₁.IsNullHomotopic n p (q + d)) (LinearMap.ext fun u => ?_)).mp t
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinkMarking.Carrier.trans, map_sub, rename_rename]
    abel
  carry_comp {p q p' q' f f'} hf hf' := by
    have t := (h₁.carry_comp (h.isChainMap hf) (h'.isChainMap hf')).add
      (h₁.isNullHomotopic_source (h.carry_comp hf hf'))
    refine (congrArg (L₁.source.IsNullHomotopic n (p + p') (q + q'))
      (LinearMap.ext fun u => ?_)).mp t
    show a₁.proj (a.proj (f' (b.incl (b₁.incl (b₁.proj (b.proj (f (a.incl (a₁.incl u))))))))) -
        a₁.proj (a.proj (f' (b.incl (b.proj (f (a.incl (a₁.incl u))))))) +
      a₁.proj (a.proj (f' (b.incl (b.proj (f (a.incl (a₁.incl u)))))) -
        a.proj (f' (f (a.incl (a₁.incl u))))) =
      a₁.proj (a.proj (f' (b.incl (b₁.incl (b₁.proj (b.proj (f (a.incl (a₁.incl u))))))))) -
        a₁.proj (a.proj (f' (f (a.incl (a₁.incl u)))))
    rw [map_sub]
    abel

end IsCarriage

/-- Nothing is carried by the identities. -/
theorem isCarriage_refl (L : DiagramMatching D D') :
    IsCarriage n (LinkMarking.Carrier.refl L.marking) (LinkMarking.Carrier.refl L.marking') where
  isChainMap hf := hf
  isNullHomotopic hf := hf
  isNullHomotopic_of_carry _ hf := hf
  induces _ _ _ hφ := hφ
  isNullHomotopic_source hf := hf
  carry_scale {p q d f P} _ _ := by
    refine (congrArg (L.IsNullHomotopic n p (q + d)) (LinearMap.ext fun u => ?_)).mp
      (L.isNullHomotopic_zero (n := n) p (q + d))
    simp [LinkMarking.Carrier.refl]
  carry_comp {p q p' q' f f'} _ _ := by
    refine (congrArg (L.source.IsNullHomotopic n (p + p') (q + q'))
      (LinearMap.ext fun u => ?_)).mp
      (L.source.isNullHomotopic_zero (n := n) (p + p') (q + q'))
    exact (sub_self (f' (f u))).symm

/-! ### Renamings -/

namespace Renamed

/-- The replacements of the first diagram by itself keep renamings. -/
def source (Q : L.Renamed L₀) : L.source.Renamed L₀.source where
  left := Q.left
  right := Q.left
  left_follows := Q.left_follows
  right_follows := Q.left_follows
  crossings_eq := congrArg (fun σ => σ.trans σ.symm) Q.crossings_eq
  mark_mem m l := by
    constructor <;> intro h <;> obtain ⟨x, hx, hx'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    · obtain ⟨y, rfl⟩ := Q.right.mark.surjective x
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨y, (Q.mark_mem m y).1 hx,
        (PEquiv.mem_iff_mem _).2 ((Q.mark_mem l y).1 ((PEquiv.mem_iff_mem _).1 hx'))⟩
    · exact (PEquiv.mem_trans _ _ _ _).2 ⟨_, (Q.mark_mem m x).2 hx,
        (PEquiv.mem_iff_mem _).2 ((Q.mark_mem l x).2 ((PEquiv.mem_iff_mem _).1 hx'))⟩
  arc_mem m l := by
    constructor <;> intro h <;> obtain ⟨x, hx, hx'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    · obtain ⟨y, rfl⟩ := Q.right.arc.surjective x
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨y, (Q.arc_mem m y).1 hx,
        (PEquiv.mem_iff_mem _).2 ((Q.arc_mem l y).1 ((PEquiv.mem_iff_mem _).1 hx'))⟩
    · exact (PEquiv.mem_trans _ _ _ _).2 ⟨_, (Q.arc_mem m x).2 hx,
        (PEquiv.mem_iff_mem _).2 ((Q.arc_mem l x).2 ((PEquiv.mem_iff_mem _).1 hx'))⟩

/-- Renamings carry chain maps. -/
theorem isCarriage (Q : L.Renamed L₀) :
    IsCarriage n (LinkMarking.Carrier.ofRelabelling Q.left)
      (LinkMarking.Carrier.ofRelabelling Q.right) where
  isChainMap hf := ((Q.push_spec _).1 hf).1
  isNullHomotopic hf := (Q.push_spec _).2.2 hf
  isNullHomotopic_of_carry _ hf := (Q.push_spec _).2.1 hf
  induces hf hp φ hφ := ((Q.push_spec _).1 hf).2 hp φ hφ
  isNullHomotopic_source hf := (Q.source.push_spec _).2.2 hf
  carry_scale {p q d f P} _ _ := by
    refine (congrArg (L₀.IsNullHomotopic n p (q + d)) (LinearMap.ext fun u => ?_)).mp
      (L₀.isNullHomotopic_zero (n := n) p (q + d))
    simp only [LinkMarking.Carrier.ofRelabelling, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinkMarking.scale, DistribSMul.toLinearMap_apply, LinearMap.zero_apply]
    rw [eq_comm, sub_eq_zero]
    refine congrArg (fun w => LinkMarking.renameChains Q.right (f w)) ?_
    refine (LinkMarking.renameChains Q.left).injective ?_
    rw [LinearEquiv.apply_symm_apply, LinkMarking.renameChains_smul, LinearEquiv.apply_symm_apply]
  carry_comp {p q p' q' f f'} _ _ := by
    refine (congrArg (L₀.source.IsNullHomotopic n (p + p') (q + q'))
      (LinearMap.ext fun u => ?_)).mp
      (L₀.source.isNullHomotopic_zero (n := n) (p + p') (q + q'))
    let g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := f'
    let w : L.marking.Chain := (LinkMarking.renameChains Q.left).symm u
    show (0 : L₀.marking.Chain) = LinkMarking.renameChains Q.left
        (g ((LinkMarking.renameChains Q.right).symm (LinkMarking.renameChains Q.right (f w)))) -
      LinkMarking.renameChains Q.left (g (f w))
    rw [LinearEquiv.symm_apply_apply, sub_self]

end Renamed

/-! ### Marks added inside -/

namespace InsideRefinement

/-- The replacement of the first diagram by itself has the marks added inside too. -/
def source (R : InsideRefinement L₀ L) : InsideRefinement L₀.source L.source where
  left := R.left
  right := R.left
  addsInside := ⟨R.addsInside.circleMarks_pos,
    fun m _ hm => let ⟨_, h, _⟩ := (PEquiv.mem_trans _ _ _ _).1 hm; R.addsInside.marks _ _ h,
    fun m _ hm => let ⟨_, h, _⟩ := (PEquiv.mem_trans _ _ _ _).1 hm; R.addsInside.arcs _ _ h⟩
  addsInside' := ⟨R.addsInside.circleMarks_pos,
    fun m l hm => let ⟨_, _, h⟩ := (PEquiv.mem_trans _ _ _ _).1 ((PEquiv.mem_iff_mem _).1 hm)
      R.addsInside.marks _ _ ((PEquiv.mem_iff_mem _).1 h),
    fun m l hm => let ⟨_, _, h⟩ := (PEquiv.mem_trans _ _ _ _).1 ((PEquiv.mem_iff_mem _).1 hm)
      R.addsInside.arcs _ _ ((PEquiv.mem_iff_mem _).1 h)⟩
  crossings_eq := congrArg (fun σ => σ.trans σ.symm) R.crossings_eq
  marks_iff m l := by
    constructor <;> intro h <;> obtain ⟨x, hx, hx'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    · obtain ⟨y, rfl⟩ := R.addsInside'.marks x _ ((PEquiv.mem_iff_mem _).2 hx)
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨y, (R.marks_iff m y).1 hx,
        (PEquiv.mem_iff_mem _).2 ((R.marks_iff l y).1 ((PEquiv.mem_iff_mem _).1 hx'))⟩
    · exact (PEquiv.mem_trans _ _ _ _).2 ⟨_, (R.marks_iff m x).2 hx,
        (PEquiv.mem_iff_mem _).2 ((R.marks_iff l x).2 ((PEquiv.mem_iff_mem _).1 hx'))⟩
  arcs_iff m l := by
    constructor <;> intro h <;> obtain ⟨x, hx, hx'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    · obtain ⟨y, rfl⟩ := R.addsInside'.arcs x _ ((PEquiv.mem_iff_mem _).2 hx)
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨y, (R.arcs_iff m y).1 hx,
        (PEquiv.mem_iff_mem _).2 ((R.arcs_iff l y).1 ((PEquiv.mem_iff_mem _).1 hx'))⟩
    · exact (PEquiv.mem_trans _ _ _ _).2 ⟨_, (R.arcs_iff m x).2 hx,
        (PEquiv.mem_iff_mem _).2 ((R.arcs_iff l x).2 ((PEquiv.mem_iff_mem _).1 hx'))⟩

/-- An inclusion for the replacement is one for that of the first diagram by itself. -/
lemma isInclusion_source (R : InsideRefinement L₀ L) {I : L₀.marking.Chain →ₗ[ℚ] L.marking.Chain}
    (hI : L.IsInclusion n R.addsInside I) : L.source.IsInclusion n R.source.addsInside I := by
  refine ⟨hI.project_apply, IsChainMap.restrict (L := (L.exclusion R.addsInside).symm)
    hI.isChainMap (σ := (L.source.exclusion R.source.addsInside).symm.crossings)
    (τ := (L.source.exclusion R.source.addsInside).symm.marks)
    (α := (L.source.exclusion R.source.addsInside).symm.arcs)
    (hσ := PEquiv.symm_le_symm fun c c' hc => ?_)
    (hslot := (L.source.exclusion R.source.addsInside).symm.slot_eq)
    (harc := (L.source.exclusion R.source.addsInside).symm.arc_eq)
    (PEquiv.symm_le_symm fun c c' hc => ?_)
    (PEquiv.symm_le_symm fun c c' hc => ?_),
    IsNullHomotopic.restrict (L := L.source) hI.isNullHomotopic
      (σ := L.source.source.crossings) (τ := L.source.source.marks) (α := L.source.source.arcs)
      (hσ := PEquiv.trans_trans_symm_le _ _) (hslot := L.source.source.slot_eq)
      (harc := L.source.source.arc_eq) (PEquiv.trans_trans_symm_le _ _)
      (PEquiv.trans_trans_symm_le _ _)⟩
  · obtain ⟨e, d, hd⟩ := mem_exclusion_crossings.1 hc
    obtain ⟨z, hz, -⟩ := (PEquiv.mem_trans _ _ _ _).1 hd
    exact mem_exclusion_crossings.2 ⟨e, z, hz⟩
  · obtain ⟨e, d, hd⟩ := mem_exclusion_marks.1 hc
    obtain ⟨z, hz, -⟩ := (PEquiv.mem_trans _ _ _ _).1 hd
    exact mem_exclusion_marks.2 ⟨e, z, hz⟩
  · obtain ⟨e, d, hd⟩ := mem_exclusion_arcs.1 hc
    obtain ⟨z, hz, -⟩ := (PEquiv.mem_trans _ _ _ _).1 hd
    exact mem_exclusion_arcs.2 ⟨e, z, hz⟩

/-- Inclusions carry chain maps. -/
theorem isCarriage (R : InsideRefinement L₀ L) {I : L₀.marking.Chain →ₗ[ℚ] L.marking.Chain}
    {I' : L₀.marking'.Chain →ₗ[ℚ] L.marking'.Chain} (hI : L.IsInclusion n R.addsInside I)
    (hI' : L.symm.IsInclusion n R.addsInside' I') :
    IsCarriage n (LinkMarking.Carrier.ofRefinement R.left I hI.project_apply)
      (LinkMarking.Carrier.ofRefinement R.right I' hI'.project_apply) where
  isChainMap hf := R.isChainMap_project_comp hI hf
  isNullHomotopic hf := R.isNullHomotopic_project_comp hI hf
  isNullHomotopic_of_carry hf hg := R.isNullHomotopic_of_project_comp hI hI' hf hg
  induces hf hp φ hφ := R.induces_project_comp hI hf hp hφ
  isNullHomotopic_source hf := R.source.isNullHomotopic_project_comp (R.isInclusion_source hI) hf
  carry_scale {p q d f P} hf hP := by
    have hC := IsChainMap.comp_isNullHomotopic (L := L.source) (L' := L) rfl hf hI.isNullHomotopic
    rw [zero_add p, zero_add q] at hC
    have hD := IsNullHomotopic.comp (L := L.source) (L' := L) rfl
      (IsNullHomotopic.restrict_source_trans hC) (isChainMap_scale (L := L) (n := n) hP)
    rw [zero_add p, add_comm d q] at hD
    refine (congrArg (L₀.IsNullHomotopic n p (q + d)) (LinearMap.ext fun u => ?_)).mp
      (R.isNullHomotopic_project_comp hI (IsNullHomotopic.restrict_source_trans hD))
    show R.right.project (f (I (R.left.project (P • I u)) - P • I u)) =
      R.right.project (f (I (rename R.left.retract P • u))) - R.right.project (f (P • I u))
    rw [R.left.project_smul, hI.project_apply, map_sub, map_sub]
    rfl
  carry_comp {p q p' q' f f'} hf hf' := by
    have hA := IsNullHomotopic.comp (L := L) (L' := L.symm.source) rfl hI'.isNullHomotopic hf
    rw [add_zero p, add_zero q] at hA
    have hB := IsChainMap.comp_isNullHomotopic (L := L) (L' := L.symm) rfl hf'
      (IsNullHomotopic.restrict_trans_source hA)
    have hB' := IsNullHomotopic.restrict (L := L.trans L.symm rfl) hB (σ := L.source.crossings)
      (τ := L.source.marks) (α := L.source.arcs) (hσ := le_rfl) (hslot := L.source.slot_eq)
      (harc := L.source.arc_eq) le_rfl le_rfl
    refine (congrArg (L₀.source.IsNullHomotopic n (p + p') (q + q'))
      (LinearMap.ext fun u => ?_)).mp
      (R.source.isNullHomotopic_project_comp (R.isInclusion_source hI) hB')
    exact (congrArg R.left.project (map_sub f' (I' (R.right.project (f (I u)))) (f (I u)))).trans
      (map_sub R.left.project _ _)

end InsideRefinement

/-! ### The inside -/

/-- The carrier projects the chains of the inside to those of the coarser inside and includes
these back, the coefficients being in given marks and in their retractions. -/
def IsInsideCarrier (n : ℕ) {L₀ L : DiagramMatching D D'}
    (a : LinkMarking.Carrier L₀.marking L.marking) : Prop :=
  ∀ A, L.HasInnerMarks n A → L₀.HasInnerMarks n (a.retract '' A) ∧
    (∀ v ∈ L.innerChains A, a.proj v ∈ L₀.innerChains (a.retract '' A)) ∧
      ∀ u ∈ L₀.innerChains (a.retract '' A), a.incl u ∈ L.innerChains A

/-- Carriers that keep the inside compose. -/
theorem IsInsideCarrier.trans {a₁ : LinkMarking.Carrier L₁.marking L₀.marking}
    {a : LinkMarking.Carrier L₀.marking L.marking} (h₁ : IsInsideCarrier n a₁)
    (h : IsInsideCarrier n a) : IsInsideCarrier n (a₁.trans a) := by
  intro A hA
  obtain ⟨hA₀, hp, hi⟩ := h A hA
  obtain ⟨hA₁, hp₁, hi₁⟩ := h₁ _ hA₀
  have e : (a₁.trans a).retract '' A = a₁.retract '' (a.retract '' A) :=
    Set.image_comp a₁.retract a.retract A
  rw [e]
  exact ⟨hA₁, fun v hv => hp₁ _ (hp v hv), fun u hu => hi _ (hi₁ u hu)⟩

/-- The identity keeps the inside. -/
theorem isInsideCarrier_refl (L : DiagramMatching D D') :
    IsInsideCarrier n (LinkMarking.Carrier.refl L.marking) := by
  intro A hA
  have e : (LinkMarking.Carrier.refl L.marking).retract '' A = A := Set.image_id A
  rw [e]
  exact ⟨hA, fun v hv => hv, fun u hu => hu⟩

namespace InsideRefinement

lemma mem_innerRows_row (R : InsideRefinement L₀ L) {r : Fin L₀.marking.numRows} :
    R.left.row r ∈ L.innerRows ↔ r ∈ L₀.innerRows := by
  refine L.mem_innerRows.trans (Iff.trans ?_ L₀.mem_innerRows.symm)
  constructor
  · rintro hr r' (⟨c, c', t, hc, rfl, rfl⟩ | ⟨i, i', hi, rfl, rfl⟩)
    · exact hr _ (.inl ⟨c, c', t, R.crossings_eq ▸ hc, R.left.row_castAdd _, rfl⟩)
    · exact hr _ (.inr ⟨_, _, (R.arcs_iff i i').2 hi, R.left.row_natAdd _, rfl⟩)
  · rintro hr r' (⟨c, c', t, hc, e, rfl⟩ | ⟨j, j', hj, e, rfl⟩)
    · exact hr _ (.inl ⟨c, c', t, R.crossings_eq.symm ▸ hc,
        R.left.row.injective (e.trans (R.left.row_castAdd _).symm), rfl⟩)
    · obtain ⟨i, rfl⟩ := R.addsInside.arcs j j' hj
      obtain ⟨i', rfl⟩ := R.addsInside'.arcs j' _ ((PEquiv.mem_iff_mem _).2 hj)
      exact hr _ (.inr ⟨i, i', (R.arcs_iff i i').1 hj,
        R.left.row.injective (e.trans (R.left.row_natAdd _).symm), rfl⟩)

/-- An inclusion that keeps the inside makes a carrier that keeps it. -/
theorem isInsideCarrier (R : InsideRefinement L₀ L) {I : L₀.marking.Chain →ₗ[ℚ] L.marking.Chain}
    (hI : ∀ u, R.left.project (I u) = u)
    (hin : ∀ A, L.HasInnerMarks n A →
      ∀ u ∈ (L.coarsen R.addsInside).innerChains (R.left.retract '' A), I u ∈ L.innerChains A) :
    IsInsideCarrier n (LinkMarking.Carrier.ofRefinement R.left I hI) := by
  intro A hA
  have e : L₀.innerChains (R.left.retract '' A) =
      L₀.marking.chainsOn (R.left.retract '' A) (R.left.row ⁻¹' ↑L.innerRows)
        ↑L.innerCrossings :=
    congrArg₂ (fun ρ χ => L₀.marking.chainsOn (R.left.retract '' A) ρ χ)
      (Set.ext fun _ => R.mem_innerRows_row.symm)
      (Set.ext fun c => by simp [mem_innerCrossings, R.crossings_eq])
  refine ⟨fun r hr s => (hA.coarsen (h := R.addsInside)) r
      (mem_innerRows_coarsen.2 (R.mem_innerRows_row.2 hr)) s,
    fun v hv => e.ge (R.left.project_mem_chainsOn hv),
    fun u hu => hin A hA u ((innerChains_coarsen _).ge (e.le hu))⟩

end InsideRefinement

namespace Renamed

lemma mem_innerRows_rowEquiv (Q : L.Renamed L₀) {r : Fin L.marking.numRows} :
    Q.left.rowEquiv r ∈ L₀.innerRows ↔ r ∈ L.innerRows := by
  refine L₀.mem_innerRows.trans (Iff.trans ?_ L.mem_innerRows.symm)
  constructor
  · rintro hr r' (⟨c, c', t, hc, rfl, rfl⟩ | ⟨i, i', hi, rfl, rfl⟩)
    · refine hr _ (.inl ⟨c, c', t, Q.crossings_eq.symm ▸ hc, ?_, rfl⟩)
      refine (Q.left.rowEquiv_row c t).trans ?_
      rw [show Q.left.crossing c = c from Q.crossing_left c]
      rfl
    · exact hr _ (.inr ⟨_, _, (Q.arc_mem i i').2 hi, Q.left.rowEquiv_natAdd i, rfl⟩)
  · rintro hr r' (⟨c, c', t, hc, e, rfl⟩ | ⟨j, j', hj, e, rfl⟩)
    · refine hr _ (.inl ⟨c, c', t, Q.crossings_eq ▸ hc, Q.left.rowEquiv.injective
        (e.trans (Eq.symm ?_)), rfl⟩)
      refine (Q.left.rowEquiv_row c t).trans ?_
      rw [show Q.left.crossing c = c from Q.crossing_left c]
      rfl
    · obtain ⟨i, rfl⟩ := Q.left.arc.surjective j
      obtain ⟨i', rfl⟩ := Q.right.arc.surjective j'
      exact hr _ (.inr ⟨i, i', (Q.arc_mem i i').1 hj,
        Q.left.rowEquiv.injective (e.trans (Q.left.rowEquiv_natAdd i).symm), rfl⟩)

/-- A renaming keeps the inside. -/
theorem isInsideCarrier (Q : L.Renamed L₀) :
    IsInsideCarrier n (LinkMarking.Carrier.ofRelabelling Q.left) := by
  intro A hA
  have hcr : ∀ t : Finset (Fin D.numCrossings),
      t.map (LinkMarking.crossingEquiv Q.left).toEmbedding = t := fun t => by
    rw [show LinkMarking.crossingEquiv Q.left = Equiv.refl _ from Equiv.ext Q.crossing_left,
      Equiv.refl_toEmbedding, Finset.map_refl]
  have key : ∀ v, LinkMarking.renameChains Q.left v ∈ L₀.innerChains (Q.left.mark '' A) ↔
      v ∈ L.innerChains A := by
    intro v
    have hin : ∀ (t : Finset (Fin D.numCrossings)) (S : Finset (Fin L.marking.numRows)),
        (↑(t.map (LinkMarking.crossingEquiv Q.left).toEmbedding) ⊆
            (↑L₀.innerCrossings : Set (Fin D.numCrossings)) ∧
          ↑(S.map Q.left.rowEquiv.toEmbedding) ⊆
            (↑L₀.innerRows : Set (Fin L₀.marking.numRows))) ↔
        ↑t ⊆ (↑L.innerCrossings : Set (Fin D.numCrossings)) ∧
          ↑S ⊆ (↑L.innerRows : Set (Fin L.marking.numRows)) := fun t S => by
      rw [hcr]
      refine and_congr (by simp [Set.subset_def, mem_innerCrossings, Q.crossings_eq])
        ⟨fun h r hr => Q.mem_innerRows_rowEquiv.1 (h (Finset.mem_map_of_mem _ hr)),
          fun h r hr => ?_⟩
      obtain ⟨r, hr', rfl⟩ := Finset.mem_map.1 hr
      exact Q.mem_innerRows_rowEquiv.2 (h hr')
    have hval : ∀ t S, ∃ q : ℚ, q * q = 1 ∧
        LinkMarking.renameChains Q.left v (t.map (LinkMarking.crossingEquiv Q.left).toEmbedding)
          (S.map Q.left.rowEquiv.toEmbedding) = q • rename Q.left.mark (v t S) := fun t S =>
      ⟨_, by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp,
        LinkMarking.renameChains_apply Q.left v t S⟩
    refine ⟨fun h t S => ?_, fun h t S => ?_⟩
    · obtain ⟨q, hq, e⟩ := hval t S
      obtain ⟨h₁, h₂⟩ := h (t.map _) (S.map _)
      rw [e] at h₁ h₂
      refine ⟨?_, fun hne => (hin t S).1 (h₂ fun h0 => hne ?_)⟩
      · have h' := (supported (MvPolynomial (Fin 0) ℚ)
          (Q.left.mark '' A)).toSubmodule.smul_of_tower_mem q h₁
        rw [smul_smul, hq, one_smul] at h'
        have h'' := LinkMarking.rename_mem_supported (f := Q.left.mark.symm) (B := A)
          (by rintro _ ⟨x, hx, rfl⟩; simpa using hx) h'
        rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at h''
      · refine rename_injective _ Q.left.mark.injective ?_
        rw [map_zero, ← one_smul ℚ (rename Q.left.mark (v t S)), ← hq, mul_smul, h0, smul_zero]
    · obtain ⟨t, rfl⟩ := exists_map_eq (σ := LinkMarking.crossingEquiv Q.left) t
      obtain ⟨S, rfl⟩ := exists_map_eq (σ := Q.left.rowEquiv) S
      obtain ⟨q, -, e⟩ := hval t S
      rw [e]
      refine ⟨(supported _ _).toSubmodule.smul_of_tower_mem q
        (LinkMarking.rename_mem_supported (Set.mapsTo_image _ _) (h t S).1), fun hne => ?_⟩
      exact (hin t S).2 ((h t S).2 fun h0 => hne (by rw [h0, map_zero, smul_zero]))
  refine ⟨fun r hr s => ?_, fun v hv => (key v).2 hv, fun u hu => (key _).1 ?_⟩
  · obtain ⟨r, rfl⟩ := Q.left.rowEquiv.surjective r
    obtain ⟨t, rfl⟩ := exists_map_eq (σ := LinkMarking.crossingEquiv Q.left) s
    obtain ⟨h₁, h₂⟩ := hA r (Q.mem_innerRows_rowEquiv.1 hr) t
    constructor
    · erw [Q.left.first_rowEquiv n t r]
      exact LinkMarking.rename_mem_supported (Set.mapsTo_image _ _) h₁
    · erw [Q.left.second_rowEquiv t r]
      exact LinkMarking.rename_mem_supported (Set.mapsTo_image _ _) h₂
  · exact (congrArg (· ∈ L₀.innerChains _)
      ((LinkMarking.renameChains Q.left).apply_symm_apply u)).mpr hu

end Renamed

/-! ### Collapses -/

/-- **Along a collapse chain maps are carried in both directions by one pair of carriers**, whose
retractions are those of the collapse and which keep the chains of the inside. -/
theorem Collapse.exists_isCarriage (C : Collapse L₀ L) (n : ℕ) :
    ∃ (a : LinkMarking.Carrier L₀.marking L.marking)
      (b : LinkMarking.Carrier L₀.marking' L.marking'),
      a.retract = C.left.retract ∧ b.retract = C.right.retract ∧ IsCarriage n a b ∧
        IsCarriage (L₀ := L₀.symm) (L := L.symm) n b a ∧ IsInsideCarrier n a ∧
          IsInsideCarrier (L₀ := L₀.symm) (L := L.symm) n b := by
  refine C.induction_retract (fun M r r' => ∃ (a : LinkMarking.Carrier M.marking L.marking)
      (b : LinkMarking.Carrier M.marking' L.marking'), a.retract = r ∧ b.retract = r' ∧
        IsCarriage n a b ∧ IsCarriage (L₀ := M.symm) (L := L.symm) n b a ∧ IsInsideCarrier n a ∧
          IsInsideCarrier (L₀ := M.symm) (L := L.symm) n b) ?_ ?_ id id
    ⟨.refl _, .refl _, rfl, rfl, isCarriage_refl L, isCarriage_refl L.symm,
      isInsideCarrier_refl L, isInsideCarrier_refl L.symm⟩
  · rintro L₁ L₂ Q r r' ⟨a, b, rfl, rfl, h, h', ha, hb⟩
    exact ⟨(LinkMarking.Carrier.ofRelabelling Q.left).trans a,
      (LinkMarking.Carrier.ofRelabelling Q.right).trans b, rfl, rfl,
      Q.isCarriage.trans h h', Q.symm.isCarriage.trans h' h,
      Q.isInsideCarrier.trans ha, Q.symm.isInsideCarrier.trans hb⟩
  · rintro L₁ L₂ R r r' ⟨a, b, rfl, rfl, h, h', ha, hb⟩
    obtain ⟨I, hI, hin⟩ := exists_isInclusion n R.addsInside
    obtain ⟨I', hI', hin'⟩ := exists_isInclusion n R.addsInside'
    have h₁ := R.isCarriage hI hI'
    have h₁' := R.symm.isCarriage hI' hI
    exact ⟨(LinkMarking.Carrier.ofRefinement R.left I hI.project_apply).trans a,
      (LinkMarking.Carrier.ofRefinement R.right I' hI'.project_apply).trans b, rfl, rfl,
      h₁.trans h h', h₁'.trans h' h, (R.isInsideCarrier hI.project_apply hin).trans ha,
      (R.symm.isInsideCarrier hI'.project_apply hin').trans hb⟩

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
