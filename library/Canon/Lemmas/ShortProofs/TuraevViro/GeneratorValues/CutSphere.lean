/-
A sphere cut along a spine and closed by root cells is a sphere again.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRim

/-!
# The cut of a sphere along a spine

A spine of a sphere is connected, carries every edge of an outside cell and has, the outside cells
counted as vertices, one vertex more than edges.  For a surface with circles closed by discs these
are the circles joined by the paths of a tree.  The sphere cut along such a spine is connected and
has Euler characteristic two.

## Main definitions

* `IsSphereSpine M A Γ`: the conditions on the spine.

## Main results

* `IsSphereSpine.exists_isCutRim`: the rim.
* `IsCutRim.sameCycle_rim`: the rim is one cycle.
* `IsCutRim.component_cutMap_eq`, `IsCutRim.componentEulerChar_cutMap`: the cut is a sphere.
* `IsCutRim.exists_component_eq_inr`, `IsCutRim.eulerChar_cutMap`: the cut along any connected
  spine.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

/-- `M` decomposes a sphere, and `Γ` is a connected set of its edges that contains the edges of
the cells outside `A` and has one edge less than the vertices on it and these cells together. -/
structure IsSphereSpine (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E) : Prop where
  component_eq : ∀ d d', M.component d = M.component d'
  eulerChar : ∀ d, M.componentEulerChar (M.component d) = 2
  face_mem : ∀ d, M.edge d ∉ Γ → M.face d ∈ A
  nonempty : Γ.Nonempty
  joined : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
    (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w
  card_eq : Nat.card {v // OnSpine M Γ v} + Nat.card {f // f ∉ A} = Nat.card Γ + 1

/-- **The rim of a spine of a sphere.** -/
theorem IsSphereSpine.exists_isCutRim (hs : IsSphereSpine M A Γ) :
    ∃ ν : Perm {d // M.face d ∈ A ∧ M.edge d ∈ Γ}, IsCutRim M A Γ Subtype.val ν :=
  ShortProofs.TuraevViroExtended.exists_isCutRim hs.face_mem

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν) [Finite Rm]

include h

theorem natCard_rim_cycles_of_spine (hs : IsSphereSpine M A Γ) :
    Nat.card (Quotient (Perm.SameCycle.setoid ν)) = 1 := by
  obtain ⟨e, he⟩ := hs.nonempty
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  exact h.natCard_rim_cycles (d₀ := d) (fun _ => hs.component_eq _ _) (hs.eulerChar d) ⟨_, he⟩
    hs.joined hs.card_eq

/-- **The rim is one cycle.** -/
theorem sameCycle_rim (hs : IsSphereSpine M A Γ) (b b' : Rm) : ν.SameCycle b b' := by
  have := (Nat.card_eq_one_iff_unique.1 (h.natCard_rim_cycles_of_spine hs)).1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (Perm.SameCycle.setoid ν) b)
    (Quotient.mk _ b'))

/-- The rim is not empty. -/
theorem nonempty_of_spine (hs : IsSphereSpine M A Γ) : Nonempty Rm := by
  obtain ⟨q⟩ := (Nat.card_eq_one_iff_unique.1 (h.natCard_rim_cycles_of_spine hs)).2
  exact ⟨q.out⟩

/-- **Every component of the cut along a connected spine has a root side.** -/
theorem exists_component_eq_inr (hconn : ∀ d d', M.component d = M.component d')
    (hne : Γ.Nonempty) (x : CutDart M A Rm) :
    ∃ b, h.cutMap.component x = h.cutMap.component (.inr b) := by
  have hon : ∀ d : {d : D // M.face d ∈ A}, OnSpine M Γ (M.vert d.1) →
      ∃ b, h.cutMap.component (.inl d) = h.cutMap.component (.inr b) := fun d hd => by
    obtain ⟨b, hb⟩ := h.exists_vert_inr d hd
    exact ⟨b, component_eq_of_vert_eq hb⟩
  let Good : V → Prop := fun v => ∀ d : {d : D // M.face d ∈ A}, M.vert d.1 = v →
    ∃ b, h.cutMap.component (.inl d) = h.cutMap.component (.inr b)
  have hspine : ∀ v, OnSpine M Γ v → Good v := fun v hv d hd => hon d (by rwa [hd])
  have hflip : ∀ d, M.edge d ∉ Γ → Good (M.vert d) → Good (M.vert (M.flip d)) := by
    intro d e hg d' hd'
    by_cases hv : OnSpine M Γ (M.vert (M.flip d))
    · exact hon d' (by rwa [hd'])
    · have hm : M.face (M.flip d) ∈ A := h.face_mem _ (by rwa [M.edge_flip_eq])
      have hx : h.cutMap.flip (.inl ⟨d, h.face_mem d e⟩) = .inl ⟨M.flip d, hm⟩ :=
        h.cutFlip_inl_inner e
      rw [component_eq_of_vert_eq (h.vert_inl_eq_of_not_onSpine d' ⟨_, hm⟩ hd' (by rwa [hd'])),
        ← hx, component_flip]
      exact hg ⟨d, h.face_mem d e⟩ rfl
  have hf : ∀ d, Good (M.vert (M.flip d)) = Good (M.vert d) := fun d => by
    by_cases e : M.edge d ∈ Γ
    · exact propext (iff_of_true (hspine _ ⟨_, rfl, by rwa [M.edge_flip_eq]⟩)
        (hspine _ ⟨d, rfl, e⟩))
    · refine propext ⟨fun hg => ?_, hflip d e⟩
      have := hflip (M.flip d) (by rwa [M.edge_flip_eq]) hg
      rwa [M.flip_flip] at this
  rcases x with d | b
  · obtain ⟨e, he⟩ := hne
    obtain ⟨s, rfl⟩ := M.edge_surjective e
    have := eq_of_component_eq (M := M) (fun z => Good (M.vert z))
      (fun z => by rw [vert_rot_eq]) hf (hconn s d.1)
    exact (this ▸ hspine _ ⟨s, rfl, he⟩ : Good (M.vert d.1)) d rfl
  · exact ⟨b, rfl⟩

/-- **The cut of a sphere along a spine is connected.** -/
theorem component_cutMap_eq (hs : IsSphereSpine M A Γ) (x y : CutDart M A Rm) :
    h.cutMap.component x = h.cutMap.component y := by
  obtain ⟨b, hb⟩ := h.exists_component_eq_inr hs.component_eq hs.nonempty x
  obtain ⟨b', hb'⟩ := h.exists_component_eq_inr hs.component_eq hs.nonempty y
  rw [hb, hb']
  exact component_eq_of_face_eq (congrArg Sum.inr (Quotient.sound (h.sameCycle_rim hs b b')))

/-- **The cut of a sphere along a connected spine has Euler characteristic twice the number of
rim cycles.** -/
theorem eulerChar_cutMap (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2) (hne : Γ.Nonempty)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w) :
    (Nat.card (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid h.cutFlip)) +
        Nat.card ({f : F // f ∈ A} ⊕ Quotient (Perm.SameCycle.setoid ν)) =
      2 * Nat.card (Quotient (Perm.SameCycle.setoid ν)) := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  rw [h.natCard_cutMap_vertices, Nat.card_sum]
  -- the edges
  have hall : ∀ {D' E' : Type t} [Finite D'] {V' F' : Type t} (N : CombinatorialMapB D' V' E' F'),
      Nat.card D' = 2 * Nat.card E' := fun {D' E'} _ {V' F'} N => by
    have := natCard_darts_mem N Set.univ
    rwa [Nat.card_congr (Equiv.subtypeUnivEquiv fun d => Set.mem_univ (N.edge d)),
      Nat.card_congr (Equiv.Set.univ E')] at this
  have hD' := hall h.cutMap
  have hD := hall M
  rw [Nat.card_sum] at hD'
  have hsplit : Nat.card D = Nat.card {d // M.face d ∈ A} + Nat.card {d // M.face d ∉ A} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun d => M.face d ∈ A).symm
  have hΓ : 2 * Nat.card Γ = Nat.card Rm + Nat.card {d // M.face d ∉ A} := by
    rw [← natCard_darts_mem M Γ, ← Nat.card_sum]
    refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
      (fun b => (⟨j b, h.edge_rim b⟩ : {d // M.edge d ∈ Γ}))
      fun d => ⟨d.1, h.edge_mem_of_face_notMem d.2⟩) ⟨?_, ?_⟩)).symm
    · rintro (b | d) (b' | d') e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
      · exact congrArg Sum.inl (h.injective e)
      · exact absurd (e ▸ h.face_rim b) d'.2
      · exact absurd (e ▸ h.face_rim b') d.2
      · exact congrArg Sum.inr (Subtype.ext e)
    · intro d
      by_cases hf : M.face d.1 ∈ A
      · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨hf, d.2⟩
        exact ⟨.inl b, Subtype.ext hb⟩
      · exact ⟨.inr ⟨d.1, hf⟩, rfl⟩
  have hV : Nat.card V = Nat.card {v // OnSpine M Γ v} + Nat.card {v // ¬OnSpine M Γ v} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun v => OnSpine M Γ v).symm
  have hF : Nat.card F = Nat.card {f // f ∈ A} + Nat.card {f // f ∉ A} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun f => f ∈ A).symm
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨d₀, -⟩ := M.edge_surjective e₀
  have hk := h.natCard_onSpine_add_rim_cycles (d₀ := d₀) (fun d => hconn d d₀) (hχ d₀)
    ⟨e₀, he₀⟩ hjoin
  have hχ₀ := hχ d₀
  have huniv' : {e | M.component e = M.component d₀} = Set.univ :=
    Set.eq_univ_of_forall fun e => hconn e d₀
  rw [componentEulerChar, huniv', Set.image_univ, Set.image_univ, Set.image_univ,
    M.vert_surjective.range_eq, M.edge_surjective.range_eq, M.face_surjective.range_eq,
    Set.ncard_univ, Set.ncard_univ, Set.ncard_univ] at hχ₀
  omega

/-- **The cut of a sphere along a spine has Euler characteristic two.** -/
theorem componentEulerChar_cutMap (hs : IsSphereSpine M A Γ) (x : CutDart M A Rm) :
    h.cutMap.componentEulerChar (h.cutMap.component x) = 2 := by
  have huniv : {y | h.cutMap.component y = h.cutMap.component x} = Set.univ :=
    Set.eq_univ_of_forall fun y => h.component_cutMap_eq hs y x
  rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
    h.cutMap.vert_surjective.range_eq, h.cutMap.edge_surjective.range_eq,
    h.cutMap.face_surjective.range_eq, Set.ncard_univ, Set.ncard_univ, Set.ncard_univ,
    h.eulerChar_cutMap hs.component_eq hs.eulerChar hs.nonempty hs.joined,
    h.natCard_rim_cycles_of_spine hs]
  rfl

end IsCutRim

end ShortProofs.TuraevViroExtended
