/-
The holonomy of a system of local primitives with locally constant transition functions.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# Holonomy of local primitives

Let `X` be a space covered by open sets `U a` and let `g a : X → G` be functions with values
in a group such that on every overlap `U a ∩ U b` the quotient `g b * (g a)⁻¹` is locally
constant (`Topology.LocalPrimitives`). This is the situation of the local primitives of a flat
connection, any two of which differ by a constant left factor. Such a system has a holonomy
along every path: cut the path into pieces `γ_i` from `x_i` to `x_{i+1}`, each inside one
`U a_i`, and multiply the elements `(g a_i x_i)⁻¹ * g a_i x_{i+1}`. The result depends neither
on the subdivision nor on the path within its homotopy class.

The file proves this through a covering space rather than by subdivisions: the graphs of the
functions `h * g a` over the sets `U a` are the sheets of a covering of `X` with total space
`X × G`, on which `G` acts by left translations, and the holonomy of a path is the end point
of its lift that starts at the unit element.

* `Topology.LocalPrimitives.isCoveringMap_pt`: the covering.
* `Topology.LocalPrimitives.hol`: the holonomy of a path, with
  `hol_trans` (multiplicativity), `hol_eq_of_homotopic` (homotopy invariance) and
  `hol_eq_of_forall_mem` (a path inside `U a` has holonomy `(g a x)⁻¹ * g a y`).
* `Topology.LocalPrimitives.holHom`: the holonomy representation of the opposite of the
  fundamental group.
-/

open Set Topology unitInterval

universe u v w

namespace Topology

/-- A system of local primitives on a space `X` with values in a group `G`: open sets `U a`
that cover `X` and functions `g a : X → G` such that on every overlap `U a ∩ U b` the function
`y ↦ g b y * (g a y)⁻¹` is locally constant. No continuity of the functions `g a` is asked;
their values outside `U a` play no role. -/
structure LocalPrimitives (ι : Type w) (X : Type u) [TopologicalSpace X] (G : Type v)
    [Group G] where
  /-- The open sets of the cover. -/
  U : ι → Set X
  /-- The local primitives; `g a` is used on `U a` only. -/
  g : ι → X → G
  /-- The sets `U a` are open. -/
  isOpen_U (a : ι) : IsOpen (U a)
  /-- The sets `U a` cover the space. -/
  exists_mem_U (x : X) : ∃ a, x ∈ U a
  /-- On an overlap, two local primitives differ by a locally constant left factor. -/
  eventually_eq (a b : ι) (x : X) (hxa : x ∈ U a) (hxb : x ∈ U b) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ U a → y ∈ U b → g b y * (g a y)⁻¹ = g b x * (g a x)⁻¹

namespace LocalPrimitives

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The total space of the covering space of `X` that a system of local primitives defines:
the pairs of a point of `X` and an element of `G`, with the topology in which the graphs of
the functions `h * g a` over `U a` are the sheets. -/
structure Total (c : LocalPrimitives ι X G) where
  /-- The point of the base. -/
  pt : X
  /-- The element of the group. -/
  val : G

variable (c : LocalPrimitives ι X G)

/-- The topology of the total space: a set is open when its inverse images under all the
local sections `y ↦ (y, h * g a y)` over the sets `U a` are open. -/
instance : TopologicalSpace c.Total where
  IsOpen W := ∀ (a : ι) (h : G), IsOpen {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W}
  isOpen_univ a h := by simpa using c.isOpen_U a
  isOpen_inter W₁ W₂ h₁ h₂ a h := by
    have : {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W₁ ∩ W₂} =
        {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W₁} ∩
          {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W₂} := by
      ext y
      exact ⟨fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1⟩, ⟨ha, h2⟩⟩, fun ⟨⟨ha, h1⟩, ⟨_, h2⟩⟩ => ⟨ha, h1, h2⟩⟩
    rw [this]
    exact (h₁ a h).inter (h₂ a h)
  isOpen_sUnion S hS a h := by
    have : {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ ⋃₀ S} =
        ⋃ W ∈ S, {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W} := by
      ext y
      constructor
      · rintro ⟨ha, W, hW, hy⟩
        exact mem_biUnion hW ⟨ha, hy⟩
      · intro hy
        obtain ⟨W, hW, ha, hyW⟩ := mem_iUnion₂.1 hy
        exact ⟨ha, W, hW, hyW⟩
    rw [this]
    exact isOpen_biUnion fun W hW => hS W hW a h

/-- A subset of the total space is open exactly when its inverse images under the local
sections `y ↦ (y, h * g a y)` over the sets `U a` are open. -/
theorem isOpen_total_iff {W : Set c.Total} :
    IsOpen W ↔ ∀ (a : ι) (h : G),
      IsOpen {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W} :=
  Iff.rfl

/-- The projection of the total space to the base is continuous. -/
theorem continuous_pt : Continuous (Total.pt : c.Total → X) := by
  refine continuous_def.2 fun V hV => (c.isOpen_total_iff).2 fun a h => ?_
  exact (c.isOpen_U a).inter hV

/-- The local sections `y ↦ (y, h * g a y)` over `U a` are continuous. -/
theorem continuous_section (a : ι) (h : G) :
    Continuous fun y : c.U a => (⟨y, h * c.g a y⟩ : c.Total) := by
  refine continuous_def.2 fun W hW => ?_
  have : (fun y : c.U a => (⟨y, h * c.g a y⟩ : c.Total)) ⁻¹' W =
      Subtype.val ⁻¹' {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ W} := by
    ext y
    exact ⟨fun hy => ⟨y.2, hy⟩, fun hy => hy.2⟩
  rw [this]
  exact ((c.isOpen_total_iff).1 hW a h).preimage continuous_subtype_val

/-- The sheet over `U a` at the level `h`: the graph of `h * g a` over `U a`. -/
def sheet (a : ι) (h : G) : Set c.Total :=
  {e | e.pt ∈ c.U a ∧ e.val = h * c.g a e.pt}

/-- The sheets are open. -/
theorem isOpen_sheet (a : ι) (h : G) : IsOpen (c.sheet a h) := by
  refine (c.isOpen_total_iff).2 fun b h' => isOpen_iff_mem_nhds.2 ?_
  rintro x ⟨hxb, hxa, hx⟩
  obtain ⟨V, hV, hconst⟩ := c.eventually_eq a b x hxa hxb
  filter_upwards [hV, (c.isOpen_U a).mem_nhds hxa, (c.isOpen_U b).mem_nhds hxb]
    with y hyV hya hyb
  refine ⟨hyb, hya, ?_⟩
  have h1 := hconst y hyV hya hyb
  have hx' : h' * c.g b x = h * c.g a x := hx
  change h' * c.g b y = h * c.g a y
  calc h' * c.g b y = h' * (c.g b y * (c.g a y)⁻¹ * c.g a y) := by
        rw [inv_mul_cancel_right]
    _ = h' * c.g b x * ((c.g a x)⁻¹ * c.g a y) := by rw [h1]; simp only [mul_assoc]
    _ = h * c.g a y := by rw [hx', mul_assoc, mul_inv_cancel_left]

/-- The projection of the total space of a system of local primitives is a covering map: over
`U a` the total space is the disjoint union of the sheets, indexed by the group. -/
theorem isCoveringMap_pt : IsCoveringMap (Total.pt : c.Total → X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  intro x
  obtain ⟨a, ha⟩ := c.exists_mem_U x
  suffices key : IsEvenlyCovered (Total.pt : c.Total → X) x G from
    key.to_isEvenlyCovered_preimage
  refine ⟨inferInstance, c.U a, ha, c.isOpen_U a, (c.isOpen_U a).preimage c.continuous_pt, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1.pt, e.2⟩, e.1.val * (c.g a e.1.pt)⁻¹)
            invFun := fun q => ⟨⟨q.1, q.2 * c.g a q.1⟩, q.1.2⟩
            left_inv := fun e => by
              apply Subtype.ext
              change (⟨e.1.pt, e.1.val * (c.g a e.1.pt)⁻¹ * c.g a e.1.pt⟩ : c.Total) = e.1
              rw [inv_mul_cancel_right]
            right_inv := fun q => by
              refine Prod.ext rfl ?_
              change q.2 * c.g a q.1 * (c.g a q.1)⁻¹ = q.2
              rw [mul_inv_cancel_right]
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun e => rfl⟩
  · refine Continuous.prodMk ?_ ?_
    · exact (c.continuous_pt.comp continuous_subtype_val).subtype_mk _
    · refine continuous_discrete_rng.2 fun h => ?_
      have : (fun e : (Total.pt : c.Total → X) ⁻¹' c.U a => e.1.val * (c.g a e.1.pt)⁻¹) ⁻¹' {h} =
          Subtype.val ⁻¹' c.sheet a h := by
        ext e
        constructor
        · intro he
          exact ⟨e.2, eq_mul_of_mul_inv_eq he⟩
        · intro he
          exact mul_inv_eq_of_eq_mul he.2
      rw [this]
      exact (c.isOpen_sheet a h).preimage continuous_subtype_val
  · refine Continuous.subtype_mk ?_ _
    exact continuous_prod_of_discrete_right.2 fun h => c.continuous_section a h

/-- The left translation of the total space by an element of the group. It commutes with the
projection: it is a deck transformation of the covering. -/
def translate (k : G) (e : c.Total) : c.Total :=
  ⟨e.pt, k * e.val⟩

/-- The left translations of the total space are continuous. -/
theorem continuous_translate (k : G) : Continuous (c.translate k) := by
  refine continuous_def.2 fun W hW => (c.isOpen_total_iff).2 fun a h => ?_
  have e : ∀ y : X, c.translate k ⟨y, h * c.g a y⟩ = ⟨y, k * h * c.g a y⟩ := fun y =>
    congrArg (Total.mk y) (mul_assoc k h _).symm
  have : {y : X | y ∈ c.U a ∧ (⟨y, h * c.g a y⟩ : c.Total) ∈ c.translate k ⁻¹' W} =
      {y : X | y ∈ c.U a ∧ (⟨y, k * h * c.g a y⟩ : c.Total) ∈ W} := by
    ext y
    change _ ∧ c.translate k ⟨y, h * c.g a y⟩ ∈ W ↔ _
    rw [e]
    rfl
  rw [this]
  exact (c.isOpen_total_iff).1 hW a (k * h)

variable {x y z : X}

/-- The lift of a path of the base to the total space that starts at the unit element of the
fibre over the source. -/
noncomputable def lift (γ : Path x y) : C(I, c.Total) :=
  c.isCoveringMap_pt.liftPath γ.toContinuousMap ⟨x, 1⟩ γ.source

/-- The holonomy of a path along a system of local primitives: the element of the group at
which the lift of the path that starts at the unit element ends. -/
noncomputable def hol (γ : Path x y) : G :=
  (c.lift γ 1).val

/-- The lift of a path lies over the path. -/
theorem pt_lift (γ : Path x y) (t : I) : (c.lift γ t).pt = γ t :=
  congrFun (c.isCoveringMap_pt.liftPath_lifts γ.toContinuousMap ⟨x, 1⟩ γ.source) t

/-- The lift of a path starts at the unit element. -/
theorem lift_zero (γ : Path x y) : c.lift γ 0 = ⟨x, 1⟩ :=
  c.isCoveringMap_pt.liftPath_zero γ.toContinuousMap ⟨x, 1⟩ γ.source

/-- The lift of a path ends at its holonomy. -/
theorem lift_one (γ : Path x y) : c.lift γ 1 = ⟨y, c.hol γ⟩ := by
  have h := c.pt_lift γ 1
  rw [γ.target] at h
  calc c.lift γ 1 = ⟨(c.lift γ 1).pt, (c.lift γ 1).val⟩ := rfl
    _ = ⟨y, c.hol γ⟩ := by rw [h]; rfl

/-- The lift of a path that starts at a point `e` of the fibre over the source is the
translate, by the group element of `e`, of the lift that starts at the unit element. -/
theorem liftPath_eq_translate (γ : Path x y) (e : c.Total) (he : γ.toContinuousMap 0 = e.pt) :
    c.isCoveringMap_pt.liftPath γ.toContinuousMap e he =
      (⟨c.translate e.val, c.continuous_translate e.val⟩ : C(c.Total, c.Total)).comp
        (c.lift γ) := by
  symm
  rw [IsCoveringMap.eq_liftPath_iff']
  refine ⟨funext fun t => c.pt_lift γ t, ?_⟩
  have hx : x = e.pt := γ.source.symm.trans he
  change c.translate e.val (c.lift γ 0) = _
  rw [c.lift_zero]
  change (⟨x, e.val * 1⟩ : c.Total) = _
  rw [mul_one, hx]

/-- The holonomy of a concatenation of paths is the product of the holonomies, in the order
of the paths. -/
theorem hol_trans (γ : Path x y) (γ' : Path y z) :
    c.hol (γ.trans γ') = c.hol γ * c.hol γ' := by
  have h := c.isCoveringMap_pt.liftPath_trans (e := ⟨x, 1⟩) rfl γ γ'
  have h2 := congrArg (fun Γ : C(I, c.Total) => (Γ 1).val) h
  have h3 := h2.trans (congrArg Total.val (Path.target _))
  have h4 := congrArg (fun Γ : C(I, c.Total) => (Γ 1).val)
    (c.liftPath_eq_translate γ' (c.lift γ 1)
      (γ'.source.trans ((c.pt_lift γ 1).trans γ.target).symm))
  exact h3.trans h4

/-- Homotopic paths have the same holonomy. -/
theorem hol_eq_of_homotopic {γ γ' : Path x y} (h : γ.Homotopic γ') : c.hol γ = c.hol γ' :=
  congrArg Total.val (c.isCoveringMap_pt.liftPath_apply_one_eq_of_homotopicRel h ⟨x, 1⟩
    γ.source γ'.source)

/-- The holonomy of a path that stays in one of the sets `U a` is computed by the local
primitive `g a`. -/
theorem hol_eq_of_forall_mem (a : ι) (γ : Path x y) (hγ : ∀ t, γ t ∈ c.U a) :
    c.hol γ = (c.g a x)⁻¹ * c.g a y := by
  let Γ : I → c.Total := fun t => ⟨γ t, (c.g a x)⁻¹ * c.g a (γ t)⟩
  have hΓ : Continuous Γ :=
    (c.continuous_section a (c.g a x)⁻¹).comp (γ.continuous.subtype_mk hγ)
  have h : Γ = c.lift γ := by
    refine (c.isCoveringMap_pt.eq_liftPath_iff _).2 ⟨hΓ, funext fun t => rfl, ?_⟩
    change (⟨γ 0, (c.g a x)⁻¹ * c.g a (γ 0)⟩ : c.Total) = _
    rw [γ.source, inv_mul_cancel]
  have h1 : (Γ 1).val = c.hol γ := by rw [h]; rfl
  rw [← h1]
  change (c.g a x)⁻¹ * c.g a (γ 1) = _
  rw [γ.target]

/-- The holonomy of a constant path is the unit element. -/
theorem hol_refl (x : X) : c.hol (Path.refl x) = 1 := by
  obtain ⟨a, ha⟩ := c.exists_mem_U x
  rw [c.hol_eq_of_forall_mem a (Path.refl x) fun _ => ha, inv_mul_cancel]

/-- The holonomy of the reverse of a path is the inverse of its holonomy. -/
theorem hol_symm (γ : Path x y) : c.hol γ.symm = (c.hol γ)⁻¹ := by
  have h := c.hol_eq_of_homotopic ⟨Path.Homotopy.reflTransSymm γ⟩
  rw [c.hol_refl, c.hol_trans] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The holonomy of a homotopy class of paths. -/
noncomputable def holQuotient (γ : Path.Homotopic.Quotient x y) : G :=
  Quotient.lift (fun γ : Path x y => c.hol γ) (fun _ _ h => c.hol_eq_of_homotopic h) γ

/-- The holonomy of the class of a path is the holonomy of the path. -/
@[simp]
theorem holQuotient_mk (γ : Path x y) : c.holQuotient (Path.Homotopic.Quotient.mk γ) = c.hol γ :=
  rfl

/-- The holonomy representation of a system of local primitives: the homomorphism from the
opposite of the fundamental group at `x` that sends the class of a loop to its holonomy. The
opposite group appears because the product of two loops in Mathlib's fundamental group is
their concatenation in the reverse order. -/
noncomputable def holHom (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun γ := c.holQuotient (FundamentalGroup.toPath γ.unop)
  map_one' := c.hol_refl x
  map_mul' γ₁ γ₂ := by
    induction γ₁ using MulOpposite.rec' with | _ γ₁ => ?_
    induction γ₂ using MulOpposite.rec' with | _ γ₂ => ?_
    induction γ₁ using Path.Homotopic.Quotient.ind with | mk γ₁ => ?_
    induction γ₂ using Path.Homotopic.Quotient.ind with | mk γ₂ => ?_
    exact c.hol_trans γ₁ γ₂

/-- The holonomy representation sends the class of a loop to the holonomy of the loop. -/
theorem holHom_apply (γ : Path x x) :
    c.holHom x (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      c.hol γ :=
  rfl

end LocalPrimitives

end Topology
