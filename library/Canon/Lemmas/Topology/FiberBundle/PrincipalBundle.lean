/-
First properties and constructions of principal bundles with a right action.
-/
import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.OpenQuotient

/-!
# First properties and constructions of principal bundles

For a principal bundle `P : PrincipalBundle G B`, with the group acting on the total space on
the right (`op g • p` is `p · g`): the projection is continuous, open and surjective, the action
is free, and the fibres of the projection are the orbits.  In a local trivialisation that carries
the action to right multiplication, the point with coordinates `(b, g)` is `(b, 1) · g`.

## Constructions

* `PrincipalBundle.trivial B G`: the product `B × G`, the group acting by right multiplication
  on the second factor.
* `PrincipalBundle.ofIsCoveringMap`: a surjective covering map with a discrete group acting on
  the right, simply transitively on each fibre.
* `PrincipalBundle.realLine`: the real line over the circle `ℝ / ℤ`, the integers acting by
  translations.
* `PrincipalBundle.signAction`: the integers acting on the real line through the sign.
-/

open Bundle MulOpposite Set

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

/-- The projection of a principal bundle is continuous. -/
theorem continuous_proj (P : PrincipalBundle.{u} G B) : Continuous P.proj := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  exact e.continuousAt_proj (e.mem_source.mpr hb)

/-- The projection of a principal bundle is surjective. -/
theorem surjective_proj (P : PrincipalBundle.{u} G B) : Function.Surjective P.proj := by
  intro b
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

/-- The projection of a principal bundle is an open map. -/
theorem isOpenMap_proj (P : PrincipalBundle.{u} G B) : IsOpenMap P.proj := by
  rw [isOpenMap_iff_nhds_le]
  intro p
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  exact (e.map_proj_nhds (e.mem_source.mpr hb)).ge

/-- The projection of a principal bundle is an open quotient map. -/
theorem isOpenQuotientMap_proj (P : PrincipalBundle.{u} G B) : IsOpenQuotientMap P.proj :=
  ⟨P.surjective_proj, P.continuous_proj, P.isOpenMap_proj⟩

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq (P : PrincipalBundle.{u} G B) {g : G} {p : P.E}
    (h : op g • p = p) : g = 1 := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have h1 := he p (e.mem_source.mpr hb) g
  rw [h] at h1
  exact mul_eq_left.mp h1.symm

/-- Two points of a principal bundle over the same point of the base differ by the action of a
group element. -/
theorem exists_smul_eq (P : PrincipalBundle.{u} G B) {p q : P.E} (h : P.proj p = P.proj q) :
    ∃ g : G, op g • p = q := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.mpr hb
  have hq : q ∈ e.source := e.mem_source.mpr (h ▸ hb)
  have hgp : op ((e p).2⁻¹ * (e q).2) • p ∈ e.source :=
    e.mem_source.mpr (by rw [P.proj_smul]; exact hb)
  refine ⟨(e p).2⁻¹ * (e q).2, e.injOn hgp hq ?_⟩
  change e (op ((e p).2⁻¹ * (e q).2) • p) = e q
  refine Prod.ext ?_ ?_
  · rw [e.coe_fst hgp, e.coe_fst hq, P.proj_smul, h]
  · rw [he p hp, mul_inv_cancel_left]

/-- The fibres of the projection of a principal bundle are the orbits of the group. -/
theorem proj_eq_iff (P : PrincipalBundle.{u} G B) {p q : P.E} :
    P.proj p = P.proj q ↔ ∃ g : G, op g • p = q :=
  ⟨P.exists_smul_eq, fun ⟨g, hg⟩ => by rw [← hg, P.proj_smul]⟩

/-- In a local trivialisation `e` of a principal bundle that carries the action to right
multiplication, the point with coordinates `(b, g)` is the point with coordinates `(b, 1)`
moved by `g`. -/
theorem symm_mk_eq_smul (P : PrincipalBundle.{u} G B) {e : Trivialization G P.proj}
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) {b : B}
    (hb : b ∈ e.baseSet) (g : G) :
    e.toOpenPartialHomeomorph.symm (b, g) = op g • e.toOpenPartialHomeomorph.symm (b, 1) := by
  have h0 : P.proj (e.toOpenPartialHomeomorph.symm (b, 1)) = b := e.proj_symm_apply' hb
  have hs0 : e.toOpenPartialHomeomorph.symm (b, 1) ∈ e.source :=
    e.mem_source.mpr (h0.symm ▸ hb)
  have hs : op g • e.toOpenPartialHomeomorph.symm (b, 1) ∈ e.source :=
    e.mem_source.mpr (by rw [P.proj_smul, h0]; exact hb)
  refine e.injOn (e.map_target (e.mem_target.mpr hb)) hs ?_
  change e (e.toOpenPartialHomeomorph.symm (b, g)) = e (op g • e.toOpenPartialHomeomorph.symm (b, 1))
  rw [e.apply_symm_apply' hb]
  refine Prod.ext ?_ ?_
  · rw [e.coe_fst hs, P.proj_smul, h0]
  · rw [he _ hs0, e.apply_symm_apply' hb, one_mul]

/-- The action of a group `G` on a product `B × G` by right multiplication on the second
factor, as an action of the opposite group. -/
@[reducible]
def rightMulAction (B G : Type*) [Group G] : MulAction Gᵐᵒᵖ (B × G) where
  smul a x := (x.1, x.2 * a.unop)
  one_smul x := Prod.ext rfl (mul_one x.2)
  mul_smul a b x := Prod.ext rfl (mul_assoc x.2 b.unop a.unop).symm

/-- The trivial principal bundle: the product `B × G`, on which `g` acts by right
multiplication on the second factor, with the first projection. -/
def trivial (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [ContinuousMul G] : PrincipalBundle.{u} G B :=
  letI := rightMulAction B G
  { E := B × G
    continuousSMul :=
      ⟨(continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := rfl
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl⟩ }

/-- The action on the trivial bundle is right multiplication on the second factor. -/
@[simp]
theorem trivial_smul (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [ContinuousMul G] (g : G) (x : B × G) :
    (show (trivial B G).E from (op g • (show (trivial B G).E from x))) = (x.1, x.2 * g) :=
  rfl

/-- The projection of the trivial bundle is the first projection. -/
@[simp]
theorem trivial_proj (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [ContinuousMul G] (x : B × G) : (trivial B G).proj x = x.1 :=
  rfl

/-- A surjective covering map `p : E → B`, with a discrete group `G` acting on `E` on the right
by maps that preserve `p`, simply transitively on each fibre, is a principal `G`-bundle.  Over
an evenly covered neighbourhood `U` of a point, a sheet `s` of the covering is a section, and
the local trivialisation sends `x` to `(p x, g)` for the one `g` with `s (p x) · g = x`. -/
def ofIsCoveringMap {E : Type u} [TopologicalSpace E] [DiscreteTopology G] [MulAction Gᵐᵒᵖ E]
    [ContinuousSMul Gᵐᵒᵖ E] (p : E → B) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hinv : ∀ (g : Gᵐᵒᵖ) (x : E), p (g • x) = p x)
    (htrans : ∀ x y : E, p x = p y → ∃! g : Gᵐᵒᵖ, g • x = y) : PrincipalBundle.{u} G B where
  E := E
  proj := p
  proj_smul := hinv
  exists_trivialization := fun b => by
    classical
    have hpc : Continuous p := hp.continuous
    obtain ⟨x₀, hx₀⟩ := hsurj b
    have : Nonempty (p ⁻¹' {b}) := ⟨⟨x₀, hx₀⟩⟩
    have : DiscreteTopology (p ⁻¹' {b}) := (hp b).1
    set t := (hp b).toTrivialization
    set U := t.baseSet
    have hbU : b ∈ U := (hp b).mem_toTrivialization_baseSet
    -- a sheet of the covering over `U`
    let s : B → E := fun u => t.toOpenPartialHomeomorph.symm (u, (t x₀).2)
    have hps : ∀ u ∈ U, p (s u) = u := fun u hu => t.proj_symm_apply' hu
    have hsc : ContinuousOn s U := t.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun u hu => t.mem_target.mpr hu
    -- the group element that moves the sheet to a given point
    let γ : E → G := fun x =>
      if h : p x ∈ U then (htrans (s (p x)) x (hps _ h)).exists.choose.unop else 1
    have hγ : ∀ x, p x ∈ U → op (γ x) • s (p x) = x := fun x h => by
      simp only [γ, dif_pos h, op_unop]
      exact (htrans (s (p x)) x (hps _ h)).exists.choose_spec
    have hγu : ∀ x, p x ∈ U → ∀ g : G, op g • s (p x) = x → γ x = g := fun x h g hg =>
      op_injective ((htrans (s (p x)) x (hps _ h)).unique (hγ x h) hg)
    have hsrc : t.source = p ⁻¹' U := t.source_eq
    have htc : ContinuousOn t (p ⁻¹' U) := hsrc ▸ t.toOpenPartialHomeomorph.continuousOn
    -- `γ` is locally constant over `U`
    have hγc : ContinuousOn γ (p ⁻¹' U) := by
      intro x₁ hx₁
      let W := p ⁻¹' U ∩
        (fun x => ((t x).2, (t (op (γ x₁) • s (p x))).2)) ⁻¹' {q | q.1 = q.2}
      have hmaps : MapsTo (fun x => op (γ x₁) • s (p x)) (p ⁻¹' U) t.source := fun x hx => by
        rw [hsrc]
        change p (op (γ x₁) • s (p x)) ∈ U
        rw [hinv, hps _ hx]
        exact hx
      have hW : IsOpen W := by
        refine ContinuousOn.isOpen_inter_preimage ?_ (t.open_baseSet.preimage hpc)
          (isOpen_discrete _)
        refine (continuous_snd.comp_continuousOn htc).prodMk ?_
        refine continuous_snd.comp_continuousOn
          (t.toOpenPartialHomeomorph.continuousOn.comp ?_ hmaps)
        exact continuousOn_const.smul (hsc.comp hpc.continuousOn fun x hx => hx)
      have hx₁W : x₁ ∈ W := ⟨hx₁, by
        change (t x₁).2 = (t (op (γ x₁) • s (p x₁))).2
        rw [hγ x₁ hx₁]⟩
      have hγW : ∀ x ∈ W, γ x = γ x₁ := by
        rintro x ⟨hx, hxe : (t x).2 = (t (op (γ x₁) • s (p x))).2⟩
        have hfst : (t (op (γ x₁) • s (p x))).1 = (t x).1 := by
          rw [t.coe_fst (hmaps hx), t.coe_fst (hsrc ▸ hx), hinv, hps _ hx]
        exact hγu x hx (γ x₁) (t.injOn (hmaps hx) (hsrc ▸ hx) (Prod.ext hfst hxe.symm))
      exact (continuousAt_const.congr (Filter.eventually_of_mem (hW.mem_nhds hx₁W)
        fun x hx => (hγW x hx).symm)).continuousWithinAt
    refine ⟨{ toFun := fun x => (p x, γ x)
              invFun := fun y => op y.2 • s y.1
              source := p ⁻¹' U
              target := U ×ˢ univ
              map_source' := fun x hx => ⟨hx, mem_univ _⟩
              map_target' := fun y hy => by
                change p (op y.2 • s y.1) ∈ U
                rw [hinv, hps _ hy.1]
                exact hy.1
              left_inv' := fun x hx => hγ x hx
              right_inv' := fun y hy => by
                have hp' : p (op y.2 • s y.1) = y.1 := by rw [hinv, hps _ hy.1]
                have hU' : p (op y.2 • s y.1) ∈ U := hp'.symm ▸ hy.1
                exact Prod.ext hp' (hγu _ hU' y.2 (by rw [hp']))
              open_source := t.open_baseSet.preimage hpc
              open_target := t.open_baseSet.prod isOpen_univ
              continuousOn_toFun := hpc.continuousOn.prodMk hγc
              continuousOn_invFun := (continuous_op.comp continuous_snd).continuousOn.smul
                (hsc.comp continuousOn_fst fun y hy => hy.1)
              baseSet := U
              open_baseSet := t.open_baseSet
              source_eq := rfl
              target_eq := rfl
              proj_toFun := fun _ _ => rfl }, hbU, fun x hx g => ?_⟩
    change γ (op g • x) = γ x * g
    refine hγu _ (by rw [hinv]; exact hx) _ ?_
    rw [hinv, op_mul, mul_smul, hγ x hx]

/-- The action of the integers on the real line by translations, `t · n = t + n`, as an action
of the opposite of the multiplicative copy of `ℤ`. -/
@[reducible]
def realTranslationAction : MulAction (Multiplicative ℤ)ᵐᵒᵖ ℝ where
  smul a t := t + (Multiplicative.toAdd a.unop : ℤ)
  one_smul t := by
    change t + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = t
    simp
  mul_smul a b t := by
    change t + ((Multiplicative.toAdd (b.unop * a.unop) : ℤ) : ℝ) =
      t + ((Multiplicative.toAdd b.unop : ℤ) : ℝ) + ((Multiplicative.toAdd a.unop : ℤ) : ℝ)
    rw [toAdd_mul, Int.cast_add, add_assoc]

/-- The real line over the circle `ℝ / ℤ`: a principal bundle for the discrete group of the
integers, which acts on the line by the translations `t · n = t + n`. -/
def realLine : PrincipalBundle.{0} (Multiplicative ℤ) UnitAddCircle :=
  letI := realTranslationAction
  haveI : ContinuousSMul (Multiplicative ℤ)ᵐᵒᵖ ℝ :=
    ⟨continuous_prod_of_discrete_left.mpr fun a =>
      show Continuous fun t : ℝ => t + ((Multiplicative.toAdd a.unop : ℤ) : ℝ) from
        continuous_id.add continuous_const⟩
  ofIsCoveringMap ((↑) : ℝ → UnitAddCircle) (AddCircle.isCoveringMap_coe 1)
    QuotientAddGroup.mk_surjective
    (fun a t => by
      change (((t + ((Multiplicative.toAdd a.unop : ℤ) : ℝ) : ℝ)) : UnitAddCircle) = t
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(Multiplicative.toAdd a.unop), by simp⟩)
    (fun x y h => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
      have hk' : y = x + (k : ℝ) := by
        have : (k : ℝ) = -x + y := by simpa using hk
        rw [this]; ring
      refine ⟨op (Multiplicative.ofAdd k), by rw [hk']; rfl, fun a ha => ?_⟩
      have ha' : x + ((Multiplicative.toAdd a.unop : ℤ) : ℝ) = x + (k : ℝ) := by
        rw [← hk']; exact ha
      have : Multiplicative.toAdd a.unop = k := by exact_mod_cast add_left_cancel ha'
      rw [← this]; rfl)

/-- The total space of `realLine` is the real line. -/
theorem realLine_E : realLine.E = ℝ :=
  rfl

/-- The projection of `realLine` is the quotient map `ℝ → ℝ / ℤ`. -/
theorem realLine_proj (t : ℝ) : realLine.proj t = (t : UnitAddCircle) :=
  rfl

/-- The integer `n` acts on `realLine` by the translation `t ↦ t + n`. -/
theorem realLine_smul (n : ℤ) (t : ℝ) :
    (show realLine.E from op (Multiplicative.ofAdd n) • (show realLine.E from t)) = t + (n : ℝ) :=
  rfl

/-- The action of the integers on the real line through the sign, `n • x = (-1) ^ n * x`, as an
action of the multiplicative copy of `ℤ`. With `realLine` it gives the Möbius band. -/
@[reducible]
def signAction : MulAction (Multiplicative ℤ) ℝ :=
  MulAction.compHom ℝ (zpowersHom ℝˣ (-1))

/-- In the sign action, the integer `n` sends `x` to `(-1) ^ n * x`. -/
theorem signAction_smul (n : ℤ) (x : ℝ) :
    letI := signAction
    Multiplicative.ofAdd n • x = (-1 : ℝ) ^ n * x := by
  change ((zpowersHom ℝˣ (-1) (Multiplicative.ofAdd n) : ℝˣ) : ℝ) * x = (-1 : ℝ) ^ n * x
  rw [zpowersHom_apply, toAdd_ofAdd, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

/-- The sign action of the integers on the real line is continuous. -/
theorem continuousSMul_signAction :
    letI := signAction
    ContinuousSMul (Multiplicative ℤ) ℝ :=
  letI := signAction
  ⟨continuous_prod_of_discrete_left.mpr fun a => by
    change Continuous fun x : ℝ => ((zpowersHom ℝˣ (-1) a : ℝˣ) : ℝ) * x
    exact continuous_const.mul continuous_id⟩

end PrincipalBundle
