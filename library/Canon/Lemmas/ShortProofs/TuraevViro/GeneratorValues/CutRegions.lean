/-
A sphere cut along a connected graph falls into triangulated discs, one for each cycle of the rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ComponentEuler
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceDisc

/-!
# The regions of a connected graph on a sphere

A triangulated sphere cut along a connected full spine falls into spheres, each with one root
cell.  So the triangles of each of these form a disc, and forward moves carry the decomposition to
one with one cell for each cycle of the rim.

## Main definitions

* `IsCutRim.regionTriangles`: the lifted triangles beside one cycle of the rim.

## Main results

* `IsCutRim.sameCycle_of_component_eq`, `IsCutRim.componentEulerChar_eq_two`: the spheres.
* `IsCutRim.exists_disc_region`: the discs.
* `IsCutRim.exists_reduced_of_graph`: one cell for each cycle of the rim.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB DiscMoves
open scoped Classical

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν) [Finite Rm]

include h

/-- Root sides of one cycle of the rim lie in one component. -/
theorem component_inr_eq {b b' : Rm} (e : ν.SameCycle b b') :
    h.cutMap.component (.inr b) = h.cutMap.component (.inr b') :=
  component_eq_of_face_eq (congrArg Sum.inr (Quotient.sound e))

/-- A rim side lies in the component of its root side. -/
theorem component_inl_rim (b : Rm) :
    h.cutMap.component (.inl ⟨j b, h.face_rim b⟩) = h.cutMap.component (.inr b) := by
  rw [← component_flip h.cutMap (.inr b)]
  exact congrArg h.cutMap.component (h.cutFlip_inr b).symm

section Spheres

variable (hconn : ∀ d d', M.component d = M.component d')
  (hχ : ∀ d, M.componentEulerChar (M.component d) = 2) (hne : Γ.Nonempty)
  (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
    (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)

include hconn hχ hne hjoin

theorem bijective_rim_component_and_eq_two :
    Function.Bijective (Quotient.lift (fun b => h.cutMap.component (.inr b))
      fun _ _ e => h.component_inr_eq e : Quotient (Perm.SameCycle.setoid ν) → _) ∧
      ∀ c, h.cutMap.componentEulerChar c = 2 := by
  have : Finite h.cutMap.Component := Finite.of_surjective _ Quotient.mk''_surjective
  have := Fintype.ofFinite h.cutMap.Component
  have := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid ν))
  set φ : Quotient (Perm.SameCycle.setoid ν) → h.cutMap.Component :=
    Quotient.lift (fun b => h.cutMap.component (.inr b)) fun _ _ e => h.component_inr_eq e
  have hsurj : Function.Surjective φ := by
    intro c
    induction c using Quotient.inductionOn' with
    | h x =>
      obtain ⟨b, hb⟩ := h.exists_component_eq_inr hconn hne x
      exact ⟨Quotient.mk _ b, hb.symm⟩
  have hsum := (sum_componentEulerChar h.cutMap).trans (h.eulerChar_cutMap hconn hχ hne hjoin)
  have hle : ∀ c, h.cutMap.componentEulerChar c ≤ 2 := fun c => by
    induction c using Quotient.inductionOn' with
    | h x => exact componentEulerChar_le_two h.cutMap x
  have hbound := Finset.sum_le_card_nsmul Finset.univ _ 2 fun c _ => hle c
  rw [hsum, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hbound
  have hcard : Nat.card h.cutMap.Component = Nat.card (Quotient (Perm.SameCycle.setoid ν)) := by
    have := Nat.card_le_card_of_surjective φ hsurj
    omega
  refine ⟨(Nat.bijective_iff_surjective_and_card φ).2 ⟨hsurj, hcard.symm⟩, fun c => ?_⟩
  by_contra hc
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun c _ => hle c)
    ⟨c, Finset.mem_univ c, lt_of_le_of_ne (hle c) hc⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
    nsmul_eq_mul] at hlt
  omega

/-- **A component of the cut has one cycle of the rim.** -/
theorem sameCycle_of_component_eq {b b' : Rm}
    (e : h.cutMap.component (.inr b) = h.cutMap.component (.inr b')) : ν.SameCycle b b' :=
  Quotient.exact ((h.bijective_rim_component_and_eq_two hconn hχ hne hjoin).1.1
    (a₁ := Quotient.mk _ b) (a₂ := Quotient.mk _ b') e)

/-- **A component of the cut is a sphere.** -/
theorem componentEulerChar_eq_two (x : CutDart M A Rm) :
    h.cutMap.componentEulerChar (h.cutMap.component x) = 2 :=
  (h.bijective_rim_component_and_eq_two hconn hχ hne hjoin).2 _

end Spheres

/-- The part of the cut at a root side. -/
def regionMap (b₀ : Rm) := h.cutMap.part {h.cutMap.component (.inr b₀)}

/-- Its cells that are no root cell. -/
def regionCells (b₀ : Rm) : Set (h.cutMap.face ''
    {x | h.cutMap.component x ∈ ({h.cutMap.component (.inr b₀)} : Set _)}) :=
  {f | f.1.isLeft = true}

/-- Its edges over the spine. -/
def regionSpine (b₀ : Rm) : Set (h.cutMap.edge ''
    {x | h.cutMap.component x ∈ ({h.cutMap.component (.inr b₀)} : Set _)}) :=
  {e | h.cutEdge e.1 ∈ Γ}

/-- The lifted triangles beside the cycle of a root side. -/
def regionTriangles (b₀ : Rm) :
    Finset (Finset (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)))) :=
  (Set.toFinite (h.cutTriangle ''
    {d | h.cutMap.component (.inl d) = h.cutMap.component (.inr b₀)})).toFinset

theorem mem_regionTriangles {b₀ : Rm} {t} : t ∈ h.regionTriangles b₀ ↔
    ∃ d, h.cutMap.component (.inl d) = h.cutMap.component (.inr b₀) ∧ h.cutTriangle d = t :=
  (Set.toFinite _).mem_toFinset.trans Iff.rfl

theorem face_mem_regionCells {b₀ : Rm} {x} :
    (h.regionMap b₀).face x ∈ h.regionCells b₀ ↔ ∃ d, x.1 = .inl d := by
  obtain ⟨d | b, hx⟩ := x
  · exact iff_of_true rfl ⟨d, rfl⟩
  · exact iff_of_false Bool.false_ne_true fun ⟨d, e⟩ => Sum.inr_ne_inl e

theorem next_regionMap {b₀ : Rm} (x) :
    (((h.regionMap b₀).rot⁻¹ * (h.regionMap b₀).flip) x).1 = cutStep M A ν x.1 := by
  refine h.cutMap.rot.injective ?_
  have e₁ : h.cutMap.rot (cutStep M A ν x.1) = h.cutMap.flip x.1 :=
    (congrArg (fun p : Perm (CutDart M A Rm) => h.cutMap.rot (p x.1)) h.cutMap_next).symm.trans
      (Equiv.apply_symm_apply _ _)
  refine ((part_rot_val _ _ _).symm.trans ((congrArg Subtype.val ?_).trans
    (part_flip_val _ _ x))).trans e₁.symm
  exact Equiv.apply_symm_apply _ _

theorem onSpine_regionMap {b₀ : Rm} (x) :
    OnSpine (h.regionMap b₀) (h.regionSpine b₀) ((h.regionMap b₀).vert x) ↔
      OnSpine M Γ (M.vert (cutProj M A j x.1)) := by
  constructor
  · rintro ⟨y, hy, hyΓ⟩
    exact ⟨_, h.vert_cutProj_eq (congrArg Subtype.val hy), hyΓ⟩
  · intro hx
    obtain ⟨x, hxc⟩ := x
    obtain ⟨b, hb⟩ : ∃ b, h.cutMap.vert x = h.cutMap.vert (.inr b) := by
      rcases x with d | b
      · exact h.exists_vert_inr d hx
      · exact ⟨b, rfl⟩
    refine ⟨⟨.inr b, (component_eq_of_vert_eq hb).symm.trans hxc⟩, Subtype.ext hb.symm, ?_⟩
    show M.edge (cutProj M A j (.inr b)) ∈ Γ
    rw [cutProj_inr, M.edge_flip_eq]
    exact h.edge_rim b

/-- The rim vertices of a region are the vertices of its root sides. -/
theorem exists_inr_of_onSpine {b₀ : Rm} {v}
    (hv : OnSpine (h.regionMap b₀) (h.regionSpine b₀) v) :
    ∃ b, ∃ hb : h.cutMap.component (.inr b) = h.cutMap.component (.inr b₀),
      (h.regionMap b₀).vert ⟨.inr b, hb⟩ = v := by
  obtain ⟨⟨x, hxc⟩, rfl, hxΓ⟩ := hv
  obtain ⟨b, hb⟩ : ∃ b, h.cutMap.vert x = h.cutMap.vert (.inr b) := by
    rcases x with d | b
    · exact h.exists_vert_inr d ⟨d.1, rfl, hxΓ⟩
    · exact ⟨b, rfl⟩
  exact ⟨b, (component_eq_of_vert_eq hb).symm.trans hxc, Subtype.ext hb.symm⟩

variable (hf : IsFullSpine M A Γ)

include hf

/-- **A part of the cut is full.** -/
theorem isFullSpine_region (b₀ : Rm) :
    IsFullSpine (h.regionMap b₀) (h.regionCells b₀) (h.regionSpine b₀) := by
  set N := h.regionMap b₀
  have hrot : ∀ x, (N.rot x).1 = h.cutMap.rot x.1 := fun x => part_rot_val _ _ x
  have hflip : ∀ x, (N.flip x).1 = h.cutMap.flip x.1 := fun x => part_flip_val _ _ x
  have himg : ∀ x (d : {d : D // M.face d ∈ A}), x.1 = .inl d →
      (corners N x).image (fun v => h.cutBelow v.1) = corners M d.1 := fun x d e => by
    simp only [corners, Finset.image_insert, Finset.image_singleton]
    show ({h.cutBelow (h.cutMap.vert x.1), h.cutBelow (h.cutMap.vert (N.flip x).1),
      h.cutBelow (h.cutMap.vert (N.flip (N.rot x)).1)} : Finset V) = _
    rw [hflip, hflip, hrot, e, h.cutBelow_end, h.cutBelow_end, h.cutProj_rot_inl]
    rfl
  refine ⟨fun x e => h.vert_flip_ne_vert hf x.1 ?_, fun x y e e' => Subtype.ext ?_,
    fun x hx => Subtype.ext ?_, fun x y hx hy e => ?_, fun x hx hy => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x _ => ?_⟩
  · exact hflip x ▸ congrArg Subtype.val e
  · have e₂ : h.cutMap.vert (N.flip x).1 = h.cutMap.vert (N.flip y).1 := congrArg Subtype.val e'
    rw [hflip, hflip] at e₂
    exact h.eq_of_vert_eq hf (congrArg Subtype.val e) (congrArg h.cutBelow e₂)
  · obtain ⟨d, hd⟩ := h.face_mem_regionCells.1 hx
    rw [h.next_regionMap, h.next_regionMap, h.next_regionMap, hd, cutStep_inl, cutStep_inl,
      cutStep_inl]
    exact congrArg Sum.inl (Subtype.ext (hf.next_three d.1 d.2))
  · obtain ⟨d, hd⟩ := h.face_mem_regionCells.1 hx
    obtain ⟨d', hd'⟩ := h.face_mem_regionCells.1 hy
    have := hf.eq_of_corners _ _ d.2 d'.2 (by rw [← himg x d hd, ← himg y d' hd', e])
    refine Subtype.ext (show h.cutMap.face x.1 = h.cutMap.face y.1 from ?_)
    rw [hd, hd']
    exact congrArg Sum.inl (Subtype.ext this)
  · rw [h.onSpine_regionMap] at hx hy
    refine hf.mem_of_onSpine _ hx ?_
    rw [hflip] at hy
    have e := h.cutProj_cutFlip x.1
    rwa [show cutProj M A j (h.cutMap.flip x.1) = M.flip (cutProj M A j x.1) from e] at hy
  · obtain ⟨d, hd⟩ := h.face_mem_regionCells.1 hx
    obtain ⟨v, hv, hvoff⟩ := hf.exists_off d.1 d.2
    rw [← himg x d hd, Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨y, rfl⟩ := N.vert_surjective u
    exact ⟨_, hu, fun e => hvoff ((h.onSpine_regionMap y).1 e)⟩
  · obtain ⟨b, hb, hbv⟩ := h.exists_inr_of_onSpine (⟨x, rfl, hx⟩ :
      OnSpine N (h.regionSpine b₀) (N.vert x))
    obtain ⟨x, hxc⟩ := x
    rcases x with d | c
    · refine ⟨⟨.inr b, hb⟩, fun e => Sum.inr_ne_inl (congrArg Subtype.val e), hbv, ?_⟩
      show M.edge (cutProj M A j (.inr b)) ∈ Γ
      rw [cutProj_inr, M.edge_flip_eq]
      exact h.edge_rim b
    · have hv : h.cutMap.vert (.inl ⟨j (ν⁻¹ c), h.face_rim _⟩) = h.cutMap.vert (.inr c) := by
        rw [h.vert_inl_rim, show ν (ν⁻¹ c) = c from ν.apply_symm_apply c]
      exact ⟨⟨.inl ⟨j (ν⁻¹ c), h.face_rim _⟩, (component_eq_of_vert_eq hv).trans hxc⟩,
        fun e => Sum.inl_ne_inr (congrArg Subtype.val e), Subtype.ext hv, h.edge_rim _⟩
  · obtain ⟨d | b, hxc⟩ := x
    · exact Or.inl (h.face_mem_regionCells.2 ⟨d, rfl⟩)
    · exact Or.inr (h.face_mem_regionCells.2 ⟨⟨j b, h.face_rim b⟩, by rw [hflip]; rfl⟩)

variable (hconn : ∀ d d', M.component d = M.component d')
  (hχ : ∀ d, M.componentEulerChar (M.component d) = 2) (hne : Γ.Nonempty)
  (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
    (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)

include hconn hχ hne hjoin

omit hf in
/-- **A part of the cut is a sphere with a circle as its spine.** -/
theorem isSphereSpine_region (b₀ : Rm) :
    IsSphereSpine (h.regionMap b₀) (h.regionCells b₀) (h.regionSpine b₀) := by
  set N := h.regionMap b₀
  have hflip : ∀ x, (N.flip x).1 = h.cutMap.flip x.1 := fun x => part_flip_val _ _ x
  have hcyc : ∀ {b}, h.cutMap.component (.inr b) = h.cutMap.component (.inr b₀) →
      ν.SameCycle b b₀ := h.sameCycle_of_component_eq hconn hχ hne hjoin
  have hroot : ∀ (b : Rm) hb, N.edge ⟨.inr b, hb⟩ ∈ h.regionSpine b₀ := fun b _ => by
    show M.edge (cutProj M A j (.inr b)) ∈ Γ
    rw [cutProj_inr, M.edge_flip_eq]
    exact h.edge_rim b
  have hcomp : ∀ x y, N.component x = N.component y := fun x y => by
    obtain ⟨s, hs, e⟩ := connected_part_singleton (h.cutMap.component (.inr b₀)) x y
    exact (component_apply N hs x).symm.trans (congrArg N.component e)
  refine ⟨hcomp, fun x => ?_, fun x hx => ?_, ⟨_, hroot b₀ rfl⟩, ?_, ?_⟩
  · have huniv : {y | N.component y = N.component x} = Set.univ :=
      Set.eq_univ_of_forall fun y => hcomp y x
    rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
      N.vert_surjective.range_eq, N.edge_surjective.range_eq, N.face_surjective.range_eq,
      Set.ncard_univ, Set.ncard_univ, Set.ncard_univ, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact h.componentEulerChar_eq_two hconn hχ hne hjoin (.inr b₀)
  · obtain ⟨d | b, hxc⟩ := x
    · exact h.face_mem_regionCells.2 ⟨d, rfl⟩
    · exact absurd (hroot b hxc) hx
  · intro v w hv hw
    obtain ⟨b, hb, rfl⟩ := h.exists_inr_of_onSpine hv
    obtain ⟨b', hb', rfl⟩ := h.exists_inr_of_onSpine hw
    obtain ⟨n, hn⟩ := ((hcyc hb).trans (hcyc hb').symm).exists_nat_pow_eq
    subst hn
    clear hv hw
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      have hc : h.cutMap.component (.inr ((ν ^ n) b)) = h.cutMap.component (.inr b₀) :=
        (h.component_inr_eq ⟨n, by rw [zpow_natCast]⟩).symm.trans hb
      refine (ih hc).tail ⟨⟨.inr ((ν ^ n) b), hc⟩, hroot _ _, rfl, Subtype.ext ?_⟩
      show h.cutMap.vert (N.flip ⟨.inr ((ν ^ n) b), hc⟩).1 = h.cutMap.vert (.inr ((ν ^ (n + 1)) b))
      rw [hflip, pow_succ', Perm.mul_apply]
      exact h.vert_inl_rim _
  · let S := {b // h.cutMap.component (.inr b) = h.cutMap.component (.inr b₀)}
    have hV : Nat.card {v // OnSpine N (h.regionSpine b₀) v} = Nat.card S := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun b : S => (⟨N.vert ⟨.inr b.1, b.2⟩, ⟨_, rfl, hroot _ _⟩⟩ :
          {v // OnSpine N (h.regionSpine b₀) v})) ⟨fun b b' e => ?_, fun v => ?_⟩)).symm
      · exact Subtype.ext (h.vert_inr_injective (congrArg (fun v => v.1.1) e))
      · obtain ⟨b, hb, e⟩ := h.exists_inr_of_onSpine v.2
        exact ⟨⟨b, hb⟩, Subtype.ext e⟩
    have hE : Nat.card (h.regionSpine b₀) = Nat.card S := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun b : S => (⟨N.edge ⟨.inr b.1, b.2⟩, hroot _ _⟩ : h.regionSpine b₀))
        ⟨fun b b' e => ?_, ?_⟩)).symm
      · rcases (h.cutMap.edge_eq_iff _ _).1 (congrArg (fun e => e.1.1) e) with e' | e'
        · exact Subtype.ext (Sum.inr_injective e'.symm)
        · exact absurd e' Sum.inr_ne_inl
      · rintro ⟨e, he⟩
        obtain ⟨⟨d | b, hxc⟩, rfl⟩ := N.edge_surjective e
        · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, he⟩
          obtain rfl : d = ⟨j b, h.face_rim b⟩ := Subtype.ext hb.symm
          refine ⟨⟨b, (h.component_inl_rim b).symm.trans hxc⟩, Subtype.ext (Subtype.ext ?_)⟩
          exact ((h.cutMap.edge_eq_iff _ _).2 (Or.inr rfl))
        · exact ⟨⟨b, hxc⟩, rfl⟩
    have hF : Nat.card {f // f ∉ h.regionCells b₀} = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨N.face ⟨.inr b₀, rfl⟩,
        fun e => by simpa using h.face_mem_regionCells.1 e⟩⟩⟩
      rintro ⟨f, hf₁⟩ ⟨g, hg⟩
      obtain ⟨⟨d | b, hxc⟩, rfl⟩ := N.face_surjective f
      · exact absurd (h.face_mem_regionCells.2 ⟨d, rfl⟩) hf₁
      obtain ⟨⟨d | b', hxc'⟩, rfl⟩ := N.face_surjective g
      · exact absurd (h.face_mem_regionCells.2 ⟨d, rfl⟩) hg
      exact Subtype.ext (Subtype.ext (congrArg Sum.inr
        (Quotient.sound ((hcyc hxc).trans (hcyc hxc').symm))))
    rw [hV, hE, hF]

/-- **The triangles beside each cycle of the rim form a disc.** -/
theorem exists_disc_region (b₀ : Rm) :
    ∃ w, Disc w (h.regionTriangles b₀) ∧ ∀ q ∈ w, OnSpine M Γ (h.cutBelow q) := by
  set N := h.regionMap b₀
  have hrot : ∀ x, (N.rot x).1 = h.cutMap.rot x.1 := fun x => part_rot_val _ _ x
  have hflip : ∀ x, (N.flip x).1 = h.cutMap.flip x.1 := fun x => part_flip_val _ _ x
  have hfN := h.isFullSpine_region hf b₀
  have hsN := h.isSphereSpine_region hconn hχ hne hjoin b₀
  obtain ⟨μ, hμ⟩ := hsN.exists_isCutRim
  obtain ⟨b₁⟩ := hμ.nonempty_of_spine hsN
  have honf : ∀ q, OnSpine N (h.regionSpine b₀) (hμ.cutBelow q) ↔
      OnSpine M Γ (h.cutBelow (hμ.cutBelow q).1) := fun q => by
    obtain ⟨y, hy⟩ := N.vert_surjective (hμ.cutBelow q)
    rw [← hy]
    exact h.onSpine_regionMap y
  have hinj : ∀ q q', (hμ.cutBelow q).1 = (hμ.cutBelow q').1 → q = q' := by
    intro q q' e
    have e' : hμ.cutBelow q = hμ.cutBelow q' := Subtype.ext e
    by_cases hv : OnSpine N (h.regionSpine b₀) (hμ.cutBelow q)
    · obtain ⟨a, rfl⟩ := (hμ.mem_cutRimList hsN (b₀ := b₁)).1 ((hμ.mem_cutRimList_iff hsN).2 hv)
      obtain ⟨a', rfl⟩ := (hμ.mem_cutRimList hsN (b₀ := b₁)).1
        ((hμ.mem_cutRimList_iff hsN).2 (e' ▸ hv))
      obtain ⟨⟨x, hxc⟩, hxA, hxΓ⟩ := a
      obtain ⟨⟨x', hxc'⟩, hxA', hxΓ'⟩ := a'
      obtain ⟨d, rfl⟩ := h.face_mem_regionCells.1 hxA
      obtain ⟨d', rfl⟩ := h.face_mem_regionCells.1 hxA'
      obtain ⟨c, hc⟩ := h.mem_range.2 ⟨d.2, hxΓ⟩
      obtain ⟨c', hc'⟩ := h.mem_range.2 ⟨d'.2, hxΓ'⟩
      have e₁ : h.cutMap.vert (N.flip ⟨.inl d, hxc⟩).1 =
          h.cutMap.vert (N.flip ⟨.inl d', hxc'⟩).1 := e
      rw [hflip, hflip, show h.cutMap.flip (.inl d) = .inr c from h.cutFlip_inl_rim hc,
        show h.cutMap.flip (.inl d') = .inr c' from h.cutFlip_inl_rim hc'] at e₁
      obtain rfl := h.vert_inr_injective e₁
      obtain rfl : d = d' := Subtype.ext (hc.symm.trans hc')
      rfl
    · obtain ⟨x, rfl⟩ := hμ.cutMap.vert_surjective q
      obtain ⟨x', rfl⟩ := hμ.cutMap.vert_surjective q'
      rcases x with d | a
      · rcases x' with d' | a'
        · exact hμ.vert_inl_eq_of_not_onSpine d d' e' hv
        · exact absurd (e' ▸ hμ.onSpine_cutProj_inr a') hv
      · exact absurd (hμ.onSpine_cutProj_inr a) hv
  refine ⟨(hμ.cutRimList b₁).map fun q => (hμ.cutBelow q).1, ?_, fun q hq => ?_⟩
  · convert (hμ.disc_cut hfN hsN b₁).map (fun q => (hμ.cutBelow q).1)
      (fun _ _ y _ _ _ z _ e => hinj y z e) using 1
    have himg : ∀ (x : {x // N.face x ∈ h.regionCells b₀}) (d : {d : D // M.face d ∈ A}),
        x.1.1 = .inl d → (hμ.cutTriangle x).image (fun q => (hμ.cutBelow q).1) = h.cutTriangle d :=
      fun x d e => by
      rw [show (fun q => (hμ.cutBelow q).1) = Subtype.val ∘ hμ.cutBelow from rfl,
        ← Finset.image_image, hμ.image_cutTriangle,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      show ({h.cutMap.vert x.1.1, h.cutMap.vert (N.flip x.1).1,
        h.cutMap.vert (N.flip (N.rot x.1)).1} : Finset _) = _
      rw [hflip, hflip, hrot, e]
      rfl
    ext t
    simp only [Finset.mem_image, hμ.mem_cutTriangles, h.mem_regionTriangles]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨⟨⟨.inl d, hd⟩, h.face_mem_regionCells.2 ⟨d, rfl⟩⟩, rfl⟩, himg _ d rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨d, hd⟩ := h.face_mem_regionCells.1 x.2
      exact ⟨d, hd ▸ x.1.2, (himg x d hd).symm⟩
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    exact (honf q).1 ((hμ.mem_cutRimList_iff hsN).1 hq')

/-- **Forward moves give one cell for each cycle of the rim.** -/
theorem exists_reduced_of_graph :
    ∃ X : Reduction M A Γ, (∀ e, e ∈ X.spine) ∧
      (∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) ∧
      (∀ f g, X.cellMap f = X.cellMap g ↔ f = g ∨ ∃ d d' : {d : D // M.face d ∈ A},
        M.face d.1 = f ∧ M.face d'.1 = g ∧
          h.cutMap.component (.inl d) = h.cutMap.component (.inl d')) ∧
      ∀ b b', X.cellMap (M.face (j b)) = X.cellMap (M.face (j b')) ↔ ν.SameCycle b b' := by
  choose w hw hwΓ using h.exists_disc_region hf hconn hχ hne hjoin
  have hcell : ∀ {d d' : {d : D // M.face d ∈ A}}, M.face d.1 = M.face d'.1 →
      h.cutMap.component (.inl d) = h.cutMap.component (.inl d') := fun e =>
    component_eq_of_face_eq (congrArg Sum.inl (Subtype.ext e))
  have hmem : ∀ {b} {d : {d : D // M.face d ∈ A}}, h.cutTriangle d ∈ h.regionTriangles b ↔
      h.cutMap.component (.inl d) = h.cutMap.component (.inr b) := fun {b d} => by
    rw [h.mem_regionTriangles]
    exact ⟨fun ⟨d', hd', e⟩ => (hcell (h.eq_of_cutTriangle_eq hf e.symm)).trans hd',
      fun e => ⟨d, e, rfl⟩⟩
  have hout : ∀ x : CutDart M A Rm, ∃ i : Quotient (Perm.SameCycle.setoid ν),
      h.cutMap.component x = h.cutMap.component (.inr i.out) := fun x => by
    obtain ⟨b, hb⟩ := h.exists_component_eq_inr hconn hne x
    exact ⟨Quotient.mk _ b,
      hb.trans (h.component_inr_eq
        (Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid ν) b)).symm))⟩
  obtain ⟨X, h₁, h₂, h₃⟩ := h.exists_reduced hf
    (I := Quotient (Perm.SameCycle.setoid ν)) (fun i => hw i.out)
    (fun i t ht => by
      obtain ⟨d, -, rfl⟩ := h.mem_regionTriangles.1 ht
      exact h.mem_cutTriangles.2 ⟨d, rfl⟩)
    (fun i i' t ht ht' => by
      obtain ⟨d, hd, rfl⟩ := h.mem_regionTriangles.1 ht
      rw [← Quotient.out_eq i, ← Quotient.out_eq i']
      exact Quotient.sound (h.sameCycle_of_component_eq hconn hχ hne hjoin
        (hd.symm.trans (hmem.1 ht'))))
    (fun t ht => by
      obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 ht
      obtain ⟨i, hi⟩ := hout (.inl d)
      exact ⟨i, hmem.2 hi⟩)
    fun i z hz => by
      have hside : ∀ {p}, p ∈ sides (w i.out) → p.1 ∈ w i.out ∧ p.2 ∈ w i.out := fun hp => by
        obtain ⟨m₁, m₂⟩ := mem_of_mem_pairs hp
        simp only [List.mem_append] at m₁ m₂
        exact ⟨m₁.elim id List.mem_of_mem_take, m₂.elim id List.mem_of_mem_take⟩
      have hon : OnSpine M Γ (h.cutBelow (h.cutMap.vert z)) ∧
          OnSpine M Γ (h.cutBelow (h.cutMap.vert (h.cutMap.flip z))) := by
        rcases hz with hz | hz
        exacts [⟨hwΓ _ _ (hside hz).1, hwΓ _ _ (hside hz).2⟩,
          ⟨hwΓ _ _ (hside hz).2, hwΓ _ _ (hside hz).1⟩]
      rw [cutBelow_vert, h.cutBelow_end] at hon
      exact hf.mem_of_onSpine _ hon.1 hon.2
  have h₄ : ∀ f g, X.cellMap f = X.cellMap g ↔ f = g ∨ ∃ d d' : {d : D // M.face d ∈ A},
      M.face d.1 = f ∧ M.face d'.1 = g ∧
        h.cutMap.component (.inl d) = h.cutMap.component (.inl d') := fun f g => by
    rw [h₃]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨i, ⟨d, rfl, hd⟩, ⟨d', rfl, hd'⟩⟩
      exact ⟨d, d', rfl, rfl, (hmem.1 hd).trans (hmem.1 hd').symm⟩
    · rintro ⟨d, d', rfl, rfl, e⟩
      obtain ⟨i, hi⟩ := hout (.inl d)
      exact ⟨i, ⟨d, rfl, hmem.2 hi⟩, ⟨d', rfl, hmem.2 (e.symm.trans hi)⟩⟩
  refine ⟨X, h₁, h₂, h₄, fun b b' => ?_⟩
  rw [h₄]
  constructor
  · intro e
    refine h.sameCycle_of_component_eq hconn hχ hne hjoin ?_
    rw [← h.component_inl_rim, ← h.component_inl_rim]
    rcases e with e | ⟨d, d', e₁, e₂, e⟩
    exacts [hcell e, (hcell e₁.symm).trans (e.trans (hcell e₂))]
  · exact fun e => Or.inr ⟨_, _, rfl, rfl, (h.component_inl_rim b).trans
      ((h.component_inr_eq e).trans (h.component_inl_rim b').symm)⟩

end IsCutRim

end ShortProofs.TuraevViroExtended
