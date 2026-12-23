import Canon.Lemmas.Supergeometry.Line.FermionFock
import Canon.Lemmas.Supergeometry.Line.FrameCoefficients
import Canon.Supergeometry.EuclideanLine.Twist.FockModule

/-!
# Boundary values of harmonic spinors in frames

Over the point the harmonic spinors near the core of a bordism are the harmonic spinors on its core,
which have a coefficient in every frame.

## Main definitions

* `Supermanifold.LineBordism.HasValues f i a`: the harmonic spinor `f` on the core of a bordism has
  the values `a` at an end.

## Main results

* `Supermanifold.LineBordism.IsBoundaryValue.exists_hasValues` and
  `Supermanifold.LineBordism.exists_isBoundaryValue`: the boundary values of harmonic spinors near
  the core are the values at both ends of harmonic spinors on the core.
-/

open TopologicalSpace Set Topology Module

noncomputable section

namespace Supermanifold

section

universe u

variable {L M N : Supermanifold.{u}}

/-- The composite of a local morphism with a morphism to its domain is a morphism. -/
theorem LocalHom.agreeNear_comp_ofHom (κ : LocalHom M N) (g : Hom L M) (hg : ∀ t, g t ∈ κ.domain)
    (A : Set L.space) : (κ.comp (.ofHom g)).AgreeNear A (.ofHom (κ.map.comp (g.lift hg))) := by
  refine ⟨⊤, fun x _ => mem_domain_comp.2 ⟨trivial, hg x⟩, le_rfl, fun _ _ => trivial,
    (comp_map_comp_lift κ (.ofHom g) (L.incl ⊤) (fun x => mem_domain_comp.2 ⟨trivial, hg x.1⟩)
      (fun _ => trivial) fun t => hg t.1).trans ?_⟩
  refine (congrArg κ.map.comp ?_ :
    _ = κ.map.comp ((g.lift hg).comp ((L.incl ⊤).comp (L.inclusion le_rfl))))
  have e : (ofHom g).map.comp ((L.incl ⊤).lift (U := ⊤) fun _ => trivial) =
      g.comp ((L.incl ⊤).comp (L.inclusion le_rfl)) :=
    congrArg g.comp ((incl_comp_lift _ _).trans (incl_comp_inclusion _).symm)
  exact (Hom.lift_congr e _ _).trans (Hom.lift_comp g hg _).symm

/-- The composite of a germ with a morphism is the germ of a morphism. -/
theorem Germ.mk_comp_ofHom {A : Set M.space} {B : Set N.space}
    (κ : {φ : LocalHom M N // A ⊆ φ.domain ∧ φ.image A ⊆ B}) (g : Hom L M) (hg : ∀ t, g t ∈ A)
    (h : (univ : Set L.space) ⊆ (LocalHom.ofHom g).domain ∧ (LocalHom.ofHom g).image univ ⊆ A) :
    Germ.comp (Quot.mk _ κ) (Quot.mk _ ⟨.ofHom g, h⟩) = (Quot.mk _
      ⟨.ofHom (κ.1.map.comp (g.lift fun t => κ.2.1 (hg t))), fun _ _ => trivial, by
        rintro _ ⟨t, -, rfl⟩
        exact κ.2.2 ⟨_, hg t.1, rfl⟩⟩ : Germ univ B) :=
  Quot.sound (κ.1.agreeNear_comp_ofHom g _ _)

end

variable {S S' : Supermanifold.{0}}

open LineFamily Frame

/-- Over a base without odd coordinates related odd coordinates are equal up to their factors. -/
theorem LineChart.SameOddAt.isMultipleAt [Subsingleton S.space] (hS : S.oddDim = 0)
    {M : Supermanifold.{0}} {p : Hom M S} {c c' : LineChart M} {σ σ' : ℤˣ} {y : M.space}
    (h : c.SameOddAt p c' σ σ' y) :
    IsMultipleAt c.coords.odd c'.coords.odd y (((σ : ℤ) : ℝ) * (σ' : ℤ)) := by
  obtain ⟨V, b, W, hW, hW', hV, hy, e⟩ := h
  obtain ⟨r, rfl⟩ := exists_eq_algebraMap hS b
  rw [AlgHom.commutes, AlgHom.commutes] at e
  have hp {c : LineChart M} (hW : W ≤ c.domain) : (M.functions W).parity
      (M.restrict hW c.coords.odd) = -M.restrict hW c.coords.odd :=
    ((M.restrict hW).map_parity _).symm.trans
      ((congrArg _ c.coords.parity_odd).trans (map_neg _ _))
  have e' := congrArg (M.functions W).parity e
  rw [map_zsmul, hp, map_add, map_zsmul, hp, AlgEquiv.commutes, smul_neg, smul_neg, e] at e'
  have hr := add_left_cancel ((neg_add _ _).symm.trans e')
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at hr
  rw [hr, add_zero] at e
  refine ⟨W, hW, hW', hy, ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    simpa [neg_eq_iff_eq_neg] using e

/-- The pullback of a spinor along the germ of an isometry has in a frame the coefficient that the
spinor has in the image of the frame. -/
theorem LineFamily.Frame.IsImage.isMultipleAt {Y' : LineFamily S'} {Y : LineFamily S}
    {A' : Set Y'.total.space} {A : Set Y.total.space} [Subsingleton S'.space] (hS : S'.oddDim = 0)
    {φ : Germ A' A} {b' : Y'.Frame A'} {b : Y.Frame A} (h : IsImage φ b' b)
    {C : Supermanifold.{0}} {g : Hom C Y'.total} (hg : ∀ t, g t ∈ A')
    {hg' : univ ⊆ ((LocalHom.ofHom g).domain : Set C.space) ∧ (LocalHom.ofHom g).image univ ⊆ A'}
    {U : Opens Y.total.space} {ψ : Y.total.functions U} {a : C.functions ⊤}
    (ha : (φ.comp (Quot.mk _ ⟨.ofHom g, hg'⟩)).IsPullback ψ a) {r : ℝ} (hb : b.HasCoefficient ψ r)
    {y : C.space} (hy : b'.point.1 = g y) :
    IsMultipleAt a (g.pullback _ b'.2.1.1.coords.odd) y ((b'.1 : ℤ) * r) := by
  obtain ⟨κ, rfl, hκ, hs⟩ := h
  rw [Germ.mk_comp_ofHom κ g hg] at ha
  let l := g.lift fun t => κ.2.1 (hg t)
  let k := κ.1.map.comp l
  have hl : l y = ⟨b'.point, κ.2.1 b'.point.2⟩ := Subtype.ext hy.symm
  have hU : ⊤ ≤ Opens.comap k.toContinuousMap U := fun t _ => by
    obtain ⟨W, _, h', hW, -⟩ := Germ.isPullback_mk_iff.1 ha
    obtain ⟨t, ht, rfl⟩ := h' (hW (mem_univ t))
    exact ht
  obtain rfl := ha.unique (Germ.isPullback_ofHom hU ψ)
  have h₁ : IsMultipleAt (k.pullback U ψ) (k.pullback _ b.2.1.1.coords.odd) y ((b.1 : ℤ) * r) :=
    IsMultipleAt.pullback k (((congrArg κ.1.map hl).trans hκ) ▸ hb)
  have h₂ := IsMultipleAt.pullback l (hl ▸ hs.isMultipleAt hS)
  have key (g' : Hom C Y'.total) (e : (Y'.total.incl κ.1.domain).comp l = g') :
      IsMultipleAt (k.pullback _ b.2.1.1.coords.odd) (g'.pullback _ b'.2.1.1.coords.odd) y
        (((b.1 : ℤ) : ℝ) * (b'.1 : ℤ)) := by
    subst e
    exact h₂
  refine (isMultipleAt_restrict_iff hU trivial).2 ((congrArg (IsMultipleAt _ _ _) ?_).mp
    (h₁.trans (key g (incl_comp_lift _ _))))
  rcases Int.units_eq_one_or b.1 with h | h <;> simp [h, mul_comm]

/-- An odd function near a set has a pullback along the germ of a map of the core of an object to
this set. -/
theorem LineObject.exists_isPullback_spinor (Y : LineObject S) {M : Supermanifold.{0}}
    {A : Set M.space} (i : Germ (range Y.incl) A) {U : Opens M.space} (hU : A ⊆ U)
    {ψ : M.functions U} (hψ : ψ ∈ M.oddFunctions U) :
    ∃ a : Y.Spinor, (i.comp Y.inclGerm).IsPullback ψ a.1 := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep i
  let k := κ.1.map.comp (Y.incl.lift fun t => κ.2.1 ⟨t, rfl⟩)
  have hk : ⊤ ≤ Opens.comap k.toContinuousMap U := fun t _ => hU (κ.2.2 ⟨_, ⟨t, rfl⟩, rfl⟩)
  refine ⟨⟨Y.core.restrict hk (k.pullback U ψ), ?_⟩, ?_⟩
  · exact ((Y.core.restrict hk).map_parity _).symm.trans ((congrArg _ (((k.pullback U).map_parity
      ψ).symm.trans ((congrArg _ hψ).trans (map_neg _ _)))).trans (map_neg _ _))
  · exact Germ.mk_comp_ofHom κ Y.incl (fun t => ⟨t, rfl⟩) _ ▸ Germ.isPullback_ofHom hk ψ

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {s : S.space}

/-- The coefficients of a harmonic spinor near the core. -/
theorem exists_fibreSpinor [Subsingleton S.space] (hS : S.oddDim = 0)
    {U : Opens B.family.total.space} {a : B.family.total.functions U} (hU : B.core ⊆ U)
    (ha : a ∈ harmonicSpinors B.family U) (k : ℕ) (s : S.space) :
    ∃ f : B.fibreSpinors k s, ∀ i (b : B.FibreFrame s), b.1.HasCoefficient a (f.1 (i, b)) := by
  choose f hf using fun p : Fin k × B.FibreFrame s =>
    exists_hasCoefficient (b := p.2.1) hS ha (hU p.2.1.point.2)
  refine ⟨⟨f, ?_, fun i b b' => ⟨fun h => ?_, fun h => ?_⟩⟩, fun i b => hf (i, b)⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
    exact ((continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (hf p).eventually).mono fun q hq => (hf q).unique hq
  · exact (hf (i, b')).unique (h.hasCoefficient hS (hf (i, b)))
  · exact (hf (i, b')).unique (h ▸ (hf (i, b)).neg)

variable (B) in
/-- The boundary of the core of a bordism over a point is finite. -/
theorem finite_frontier_core (hS : S.IsPoint) : (frontier B.core).Finite := by
  have h {Y : LineObject S} (φ : LocalHom Y.total B.family.total) :
      (φ.image (range Y.incl)).Finite := by
    have := Y.finite_core hS
    exact ((finite_range Y.incl).preimage Subtype.val_injective.injOn).image _
  rw [B.frontier_core]
  exact (h _).union (h _)

/-- Locally constant coefficients on the core are those of a harmonic spinor near the core. -/
theorem exists_harmonicSpinor (hS : S.IsPoint) {f : B.family.Frame B.core → ℝ}
    (hf : IsLocallyConstant f) (hf' : ∀ b b', (IsImage (.id B.core) b b' → f b' = f b) ∧
      (b' = (-b.1, b.2) → f b' = -f b)) :
    ∃ U : Opens B.family.total.space, B.core ⊆ U ∧ ∃ a ∈ harmonicSpinors B.family U,
      ∀ b : B.family.Frame B.core, b.HasCoefficient a (f b) := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨O, hO, hd⟩ := (B.finite_frontier_core hS).t2_separation
  have key (z : B.core) : ∃ (W : Opens B.family.total.space) (b : B.family.Frame B.core)
      (h : W ≤ b.2.1.1.domain), z.1 ∈ W ∧ ((W : Set B.family.total.space) ⊆ B.core ∨
        z.1 ∈ frontier B.core ∧ (W : Set B.family.total.space) ⊆ O z.1) ∧
          ∀ b' : B.family.Frame B.core, b'.point.1 ∈ W → b'.HasCoefficient
            ((((b.1 : ℤ) : ℝ) * f b) • B.family.total.restrict h b.2.1.1.coords.odd) (f b') := by
    obtain ⟨b, rfl⟩ := exists_frame z
    obtain ⟨W, hb, h⟩ := exists_hasCoefficient_smul_odd hS.2.1 hf hf' b
    by_cases hi : b.point.1 ∈ interior B.core
    · obtain ⟨hV, h⟩ := h (W ⊓ ⟨_, isOpen_interior⟩) inf_le_left
      exact ⟨_, b, hV, ⟨hb, hi⟩, .inl (inter_subset_right.trans interior_subset), h⟩
    · obtain ⟨hV, h⟩ := h (W ⊓ ⟨_, (hO b.point.1).2⟩) inf_le_left
      exact ⟨_, b, hV, ⟨hb, (hO _).1⟩, .inr ⟨⟨subset_closure b.point.2, hi⟩, inter_subset_right⟩, h⟩
  choose W b hW hz hW' h using key
  let x (z) : B.family.total.functions (W z) :=
    ((((b z).1 : ℤ) : ℝ) * f (b z)) • B.family.total.restrict (hW z) (b z).2.1.1.coords.odd
  have hg := (B.family.total.glue W x fun z z' => eq_of_locally_eq fun y hy => ?_).exists
  · obtain ⟨a, ha⟩ := hg
    refine ⟨iSup W, fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hz _⟩, a,
      mem_harmonicSpinors_of_exists hS.2.1 fun y hy => ?_, fun b' => ?_⟩
    · obtain ⟨z, hy⟩ := Opens.mem_iSup.1 hy
      exact ⟨(b z).2.1.1, (b z).2.1.2, hW z hy, _, W z, le_iSup W z, hW z, hy, ha z⟩
    · exact (hasCoefficient_restrict_iff (le_iSup W b'.point) (hz b'.point)).1
        ((ha b'.point).symm ▸ h b'.point b' (hz b'.point))
  · by_cases hyc : y ∈ B.core
    · obtain ⟨b', hb'⟩ := exists_frame (A := B.core) ⟨y, hyc⟩
      obtain rfl : b'.point.1 = y := congrArg Subtype.val hb'
      exact ((hasCoefficient_restrict_iff inf_le_left hy).2 (h z b' hy.1)).exists_restrict_eq
        ((hasCoefficient_restrict_iff inf_le_right hy).2 (h z' b' hy.2))
    · obtain ⟨hz₁, hz₂⟩ := (hW' z).resolve_left fun h => hyc (h hy.1)
      obtain ⟨hz₁', hz₂'⟩ := (hW' z').resolve_left fun h => hyc (h hy.2)
      obtain rfl : z = z' := by_contra fun e => disjoint_left.1
        (hd hz₁ hz₁' fun e' => e (Subtype.ext e')) (hz₂ hy.1) (hz₂' hy.2)
      exact ⟨_, le_rfl, hy, rfl⟩

/-- The harmonic spinor `f` on the core of a bordism has the values `a` at an end, which the germ
`i` maps to the core. -/
def HasValues (f : B.fibreSpinors 1 s) {Y : LineObject S} (i : Germ Y.refl.core B.core)
    (a : Y.Spinor) : Prop :=
  ∀ (y : Y.core.space) (b : Y.refl.family.Frame Y.refl.core) (c : B.FibreFrame s),
    b.point.1 = Y.incl y → IsImage i b c.1 →
      IsMultipleAt a.1 (Y.incl.pullback _ b.2.1.1.coords.odd) y ((b.1 : ℤ) * f.1 (0, c))

theorem hasValues_of_isPullback [Subsingleton S.space] (hS : S.oddDim = 0)
    {U : Opens B.family.total.space} {ψ : B.family.total.functions U} {f : B.fibreSpinors 1 s}
    (hf : ∀ b : B.FibreFrame s, b.1.HasCoefficient ψ (f.1 (0, b))) {Y : LineObject S}
    {i : Germ (range Y.incl) B.core} {a : Y.Spinor} (ha : (i.comp Y.inclGerm).IsPullback ψ a.1) :
    HasValues f (i.comp (.ofSubset (core_refl Y).subset)) a := fun y _ c hy h => by
  refine h.isMultipleAt hS (g := Y.incl) (fun t => (core_refl Y).superset ⟨t, rfl⟩)
    (hg' := ⟨fun _ _ => trivial, ?_⟩) ?_ (hf c) hy
  · rintro _ ⟨x, -, rfl⟩
    exact (core_refl Y).superset ⟨x.1, rfl⟩
  · exact (congrArg (Germ.IsPullback · ψ a.1) ((Germ.comp_assoc _ _ _).trans
      (congrArg i.comp (Germ.ofSubset_comp_mk _ _)))).mpr ha

/-- The boundary values of a harmonic spinor near the core are the values of a harmonic spinor on
the core. -/
theorem IsBoundaryValue.exists_hasValues (hS : S.IsPoint) {a₁ : Y₁.Spinor} {a₀ : Y₀.Spinor}
    (h : B.IsBoundaryValue a₁ a₀) (s : S.space) : ∃ f : B.fibreSpinors 1 s,
      HasValues f (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) a₁ ∧
        HasValues f (B.incoming.comp (.ofSubset (core_refl Y₀).subset)) a₀ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨U, hU, ψ, hψ, h₁, h₀⟩ := h
  obtain ⟨f, hf⟩ := exists_fibreSpinor hS.2.1 hU hψ 1 s
  exact ⟨f, hasValues_of_isPullback hS.2.1 (hf 0) h₁, hasValues_of_isPullback hS.2.1 (hf 0) h₀⟩

/-- The values of a harmonic spinor on the core at both ends are boundary values. -/
theorem exists_isBoundaryValue (hS : S.IsPoint) (f : B.fibreSpinors 1 s) :
    ∃ a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧
      HasValues f (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) a₁ ∧
        HasValues f (B.incoming.comp (.ofSubset (core_refl Y₀).subset)) a₀ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨U, hU, ψ, hψ, h⟩ := exists_harmonicSpinor hS
    (f := fun b => f.1 (0, ⟨b, Subsingleton.elim _ _⟩)) (f.2.1.comp_continuous (by fun_prop))
    fun b b' => f.2.2 0 ⟨b, _⟩ ⟨b', _⟩
  obtain ⟨a₁, h₁⟩ := Y₁.exists_isPullback_spinor B.outgoing hU hψ.1
  obtain ⟨a₀, h₀⟩ := Y₀.exists_isPullback_spinor B.incoming hU hψ.1
  exact ⟨a₁, a₀, ⟨U, hU, ψ, hψ, h₁, h₀⟩, hasValues_of_isPullback hS.2.1 (fun b => h b.1) h₁,
    hasValues_of_isPullback hS.2.1 (fun b => h b.1) h₀⟩

end LineBordism

end Supermanifold

end
