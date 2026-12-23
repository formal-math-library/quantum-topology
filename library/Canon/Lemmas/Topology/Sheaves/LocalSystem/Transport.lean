import Canon.Lemmas.Topology.Sheaves.Frame
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace

/-!
# Parallel transport in a locally constant sheaf

The étalé space of a locally constant sheaf of modules is a covering of the base. Lifting
paths to it transports the stalks along homotopy classes of paths.

## Main results

* `TopCat.Sheaf.IsLocallyConstant.isCoveringMap_base`: the covering.
* `TopCat.Sheaf.IsLocallyConstant.nonempty_transport`: the parallel transport.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology

noncomputable section

namespace TopCat

namespace Presheaf.EtaleSpace

variable {R : Type u} [Ring R] {X : TopCat.{u}} {F : X.Presheaf (ModuleCat.{u} R)}

/-- A family of germs over a continuous map is continuous if near each point it consists of the
germs of one section. -/
theorem continuous_mk {A : Type*} [TopologicalSpace A] {γ : A → X} (hγ : Continuous γ)
    {g : ∀ a, F.stalk (γ a)}
    (h : ∀ a, ∃ (U : Opens X) (s : F.obj (op U)), γ a ∈ U ∧ ∀ᶠ b in 𝓝 a, ∀ hb : γ b ∈ U,
      g b = F.germ U (γ b) hb s) :
    Continuous fun a ↦ (⟨γ a, g a⟩ : F.EtaleSpace) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, f, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun a ⟨ha, hf⟩ ↦ ?_
  obtain ⟨U, s, hU, hs⟩ := h a
  obtain ⟨W, hW, i, j, e⟩ := F.germ_eq _ hU ha s f ((hs.self_of_nhds hU).symm.trans hf)
  filter_upwards [hs, hγ.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hW)] with b hb hbW
  exact ⟨j.le hbW, (hb (i.le hbW)).trans (by
    rw [← F.germ_res_apply i _ hbW, e, F.germ_res_apply])⟩

/-- Near each point a continuous family of germs consists of the germs of one section. -/
theorem exists_section {A : Type*} [TopologicalSpace A] {γ : A → X} {g : ∀ a, F.stalk (γ a)}
    (h : Continuous fun a ↦ (⟨γ a, g a⟩ : F.EtaleSpace)) (a : A) :
    ∃ (U : Opens X) (s : F.obj (op U)), γ a ∈ U ∧ ∀ᶠ b in 𝓝 a, ∀ hb : γ b ∈ U,
      g b = F.germ U (γ b) hb s := by
  obtain ⟨U, hU, s, hs⟩ := exists_section_of_tendsto (h.tendsto a)
  exact ⟨U, s, hU, hs.mono fun b ⟨_, hb⟩ _ ↦ hb⟩

/-- A map to the étalé space over `γ` is a family of germs at the points of `γ`. -/
theorem exists_eq_mk {A : Type*} {γ : A → X} {Γ : A → F.EtaleSpace} (h : ∀ a, (Γ a).base = γ a) :
    ∃ g : ∀ a, F.stalk (γ a), Γ = fun a ↦ ⟨γ a, g a⟩ := by
  have : ∀ a, ∃ g : F.stalk (γ a), Γ a = ⟨γ a, g⟩ := fun a ↦ by
    rw [← h a]
    exact ⟨(Γ a).germ, rfl⟩
  choose g hg using this
  exact ⟨g, funext hg⟩

/-- The sum of two continuous families of germs over a map is continuous. -/
theorem continuous_mk_add {A : Type*} [TopologicalSpace A] {γ : A → X}
    {g g' : ∀ a, F.stalk (γ a)} (h : Continuous fun a ↦ (⟨γ a, g a⟩ : F.EtaleSpace))
    (h' : Continuous fun a ↦ (⟨γ a, g' a⟩ : F.EtaleSpace)) :
    Continuous fun a ↦ (⟨γ a, g a + g' a⟩ : F.EtaleSpace) := by
  refine continuous_mk (γ := γ) ((continuous_base F).comp h) fun a ↦ ?_
  obtain ⟨U, s, hU, hs⟩ := exists_section h a
  obtain ⟨U', s', hU', hs'⟩ := exists_section h' a
  refine ⟨U ⊓ U', F.map (Opens.infLELeft U U').op s + F.map (Opens.infLERight U U').op s',
    ⟨hU, hU'⟩, ?_⟩
  filter_upwards [hs, hs'] with b hb hb' hbU
  rw [map_add, F.germ_res_apply, F.germ_res_apply, hb hbU.1, hb' hbU.2]

/-- A multiple of a continuous family of germs over a map is continuous. -/
theorem continuous_mk_smul {A : Type*} [TopologicalSpace A] {γ : A → X}
    {g : ∀ a, F.stalk (γ a)} (h : Continuous fun a ↦ (⟨γ a, g a⟩ : F.EtaleSpace)) (r : R) :
    Continuous fun a ↦ (⟨γ a, r • g a⟩ : F.EtaleSpace) := by
  refine continuous_mk (γ := γ) ((continuous_base F).comp h) fun a ↦ ?_
  obtain ⟨U, s, hU, hs⟩ := exists_section h a
  refine ⟨U, r • s, hU, ?_⟩
  filter_upwards [hs] with b hb hbU
  rw [map_smul, hb hbU]

/-- Points of the étalé space over the same point are equal if their germs are. -/
theorem germ_eq {x : X} {s t : F.stalk x} (h : (⟨x, s⟩ : F.EtaleSpace) = ⟨x, t⟩) : s = t := by
  cases h
  rfl

/-- Equalities of points of the étalé space over the same point can be added. -/
theorem mk_add {x y : X} (h : x = y) {s s' : F.stalk x} {t t' : F.stalk y}
    (hs : (⟨x, s⟩ : F.EtaleSpace) = ⟨y, t⟩) (hs' : (⟨x, s'⟩ : F.EtaleSpace) = ⟨y, t'⟩) :
    (⟨x, s + s'⟩ : F.EtaleSpace) = ⟨y, t + t'⟩ := by
  subst h
  rw [germ_eq hs, germ_eq hs']

/-- Equalities of points of the étalé space can be multiplied by scalars. -/
theorem mk_smul {x y : X} (h : x = y) {s : F.stalk x} {t : F.stalk y}
    (hs : (⟨x, s⟩ : F.EtaleSpace) = ⟨y, t⟩) (r : R) :
    (⟨x, r • s⟩ : F.EtaleSpace) = ⟨y, r • t⟩ := by
  subst h
  rw [germ_eq hs]

/-- The germ of a section at two names of the same point. -/
theorem mk_germ {x y : X} (h : x = y) {U : Opens X} (hx : x ∈ U) (hy : y ∈ U) (s : F.obj (op U)) :
    (⟨x, F.germ U x hx s⟩ : F.EtaleSpace) = ⟨y, F.germ U y hy s⟩ := by
  subst h
  rfl

end Presheaf.EtaleSpace

namespace Sheaf

variable {K : Type u} [CommRing K] {X : TopCat.{u}} {F : X.Sheaf (ModuleCat.{u} K)}

open Presheaf (EtaleSpace)

/-- Over the domain of a frame the étalé space is the product with the discrete fibre. -/
def Frame.etaleHomeomorph {U : Opens X} (φ : Frame F U) :
    (EtaleSpace.base (F := F.presheaf) ⁻¹' U) ≃ₜ U × WithDiscreteTopology φ.fiber where
  toFun g := (⟨g.1.base, g.2⟩, .toTopology ⊥ ((φ.equiv g.1.base g.2).symm g.1.germ))
  invFun
  | (⟨y, hy⟩, .toTopology _ a) => ⟨⟨y, φ.equiv y hy a⟩, hy⟩
  left_inv := by
    rintro ⟨⟨y, s⟩, hy⟩
    simp only [LinearEquiv.apply_symm_apply]
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨a⟩⟩
    simp only [LinearEquiv.symm_apply_apply]
  continuous_toFun := by
    refine .prodMk (by fun_prop) ?_
    simp_rw [continuous_iff_continuousAt, ContinuousAt, nhds_discrete, Filter.tendsto_pure,
      nhds_subtype, Filter.eventually_comap]
    rintro ⟨g, hg⟩
    filter_upwards [g.eventually_nhds hg (φ.sec.hom ((φ.equiv g.base hg).symm g.germ))
      ((φ.equiv g.base hg).apply_symm_apply g.germ)]
    rintro _ ⟨hgU, hgf⟩ g' rfl
    exact congrArg _ ((LinearEquiv.symm_apply_eq _).2 hgf)
  continuous_invFun := by
    simp_rw [continuous_iff_continuousAt, continuousAt_prod_of_discrete_right]
    rintro ⟨y, ⟨a⟩⟩
    refine Continuous.continuousAt (Continuous.subtype_mk (EtaleSpace.continuous_mk
      (γ := Subtype.val) (g := fun z : U ↦ φ.equiv z z.2 a) continuous_subtype_val fun z ↦
      ⟨U, φ.sec.hom a, z.2, .of_forall fun _ _ ↦ rfl⟩) _)

/-- The étalé space of a locally constant sheaf is a covering. -/
theorem IsLocallyConstant.isCoveringMap_base (hF : F.IsLocallyConstant) :
    IsCoveringMap (EtaleSpace.base (F := F.presheaf)) := fun x ↦ by
  obtain ⟨U, hx, hU⟩ := hF x
  obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
  exact .to_isEvenlyCovered_preimage (I := WithDiscreteTopology φ.fiber)
    ⟨inferInstance, U, hx, U.isOpen, U.isOpen.preimage (EtaleSpace.continuous_base _),
      φ.etaleHomeomorph, fun _ ↦ rfl⟩

namespace IsLocallyConstant

/-- The transport of a germ along a class of paths: the end of the lift of a path to the étalé
space that begins with the germ. -/
theorem exists_monodromy_eq (hF : F.IsLocallyConstant) {x y : X}
    (q : Path.Homotopic.Quotient x y) (s : F.presheaf.stalk x) :
    ∃ t : F.presheaf.stalk y, hF.isCoveringMap_base.monodromy q ⟨⟨x, s⟩, rfl⟩ = ⟨⟨y, t⟩, rfl⟩ := by
  obtain ⟨⟨z, t⟩, h⟩ := hF.isCoveringMap_base.monodromy q ⟨⟨x, s⟩, rfl⟩
  obtain rfl : z = y := h
  exact ⟨t, rfl⟩

/-- A continuous family of germs along a path is a lift of the path to the étalé space, so its
last member is the transport of the first. -/
theorem monodromy_eq_of_continuous (hF : F.IsLocallyConstant) {x y : X} (γ : Path x y)
    {g : ∀ r, F.presheaf.stalk (γ r)}
    (hg : Continuous fun r ↦ (⟨γ r, g r⟩ : EtaleSpace F.presheaf)) {s : F.presheaf.stalk x}
    {t : F.presheaf.stalk y} (h0 : (⟨γ 0, g 0⟩ : EtaleSpace F.presheaf) = ⟨x, s⟩)
    (h1 : (⟨γ 1, g 1⟩ : EtaleSpace F.presheaf) = ⟨y, t⟩) :
    hF.isCoveringMap_base.monodromy (.mk γ) ⟨⟨x, s⟩, rfl⟩ = ⟨⟨y, t⟩, rfl⟩ := by
  have h := (hF.isCoveringMap_base.eq_liftPath_iff (γ := γ.toContinuousMap) (e := ⟨x, s⟩)
    γ.source (Γ := fun r ↦ ⟨γ r, g r⟩)).2 ⟨hg, rfl, h0⟩
  exact Subtype.ext ((congrFun h 1).symm.trans h1)

/-- Every germ at the start of a path extends to a continuous family of germs along it, and this
family ends with the transported germ. -/
theorem exists_continuous_family (hF : F.IsLocallyConstant) {x y : X} (γ : Path x y)
    {s : F.presheaf.stalk x} {t : F.presheaf.stalk y}
    (h : hF.isCoveringMap_base.monodromy (.mk γ) ⟨⟨x, s⟩, rfl⟩ = ⟨⟨y, t⟩, rfl⟩) :
    ∃ g : ∀ r, F.presheaf.stalk (γ r),
      Continuous (fun r ↦ (⟨γ r, g r⟩ : EtaleSpace F.presheaf)) ∧
        (⟨γ 0, g 0⟩ : EtaleSpace F.presheaf) = ⟨x, s⟩ ∧
          (⟨γ 1, g 1⟩ : EtaleSpace F.presheaf) = ⟨y, t⟩ := by
  have cov := hF.isCoveringMap_base
  let Γ := cov.liftPath γ.toContinuousMap ⟨x, s⟩ γ.source
  obtain ⟨g, hg⟩ := EtaleSpace.exists_eq_mk (Γ := Γ) (congrFun (cov.liftPath_lifts _ _ _))
  refine ⟨g, hg ▸ Γ.continuous, (congrFun hg 0).symm.trans (cov.liftPath_zero _ _ _),
    (congrFun hg 1).symm.trans (congrArg Subtype.val h)⟩

/-- The parallel transport of a locally constant sheaf along a class of paths. -/
def transportMap (hF : F.IsLocallyConstant) {x y : X} (q : Path.Homotopic.Quotient x y) :
    F.presheaf.stalk x →ₗ[K] F.presheaf.stalk y where
  toFun s := (hF.exists_monodromy_eq q s).choose
  map_add' s s' := by
    obtain ⟨γ⟩ := q
    obtain ⟨g, hg, h0, h1⟩ := hF.exists_continuous_family γ (hF.exists_monodromy_eq _ s).choose_spec
    obtain ⟨g', hg', h0', h1'⟩ :=
      hF.exists_continuous_family γ (hF.exists_monodromy_eq _ s').choose_spec
    have h := hF.monodromy_eq_of_continuous γ (EtaleSpace.continuous_mk_add hg hg')
      (EtaleSpace.mk_add γ.source h0 h0') (EtaleSpace.mk_add γ.target h1 h1')
    exact EtaleSpace.germ_eq (congrArg Subtype.val
      ((hF.exists_monodromy_eq _ (s + s')).choose_spec.symm.trans h))
  map_smul' c s := by
    obtain ⟨γ⟩ := q
    obtain ⟨g, hg, h0, h1⟩ := hF.exists_continuous_family γ (hF.exists_monodromy_eq _ s).choose_spec
    have h := hF.monodromy_eq_of_continuous γ (EtaleSpace.continuous_mk_smul hg c)
      (EtaleSpace.mk_smul γ.source h0 c) (EtaleSpace.mk_smul γ.target h1 c)
    exact EtaleSpace.germ_eq (congrArg Subtype.val
      ((hF.exists_monodromy_eq _ (c • s)).choose_spec.symm.trans h))

/-- The lift of a path to the étalé space ends in the transported germ. -/
theorem monodromy_eq (hF : F.IsLocallyConstant) {x y : X} (q : Path.Homotopic.Quotient x y)
    (s : F.presheaf.stalk x) :
    hF.isCoveringMap_base.monodromy q ⟨⟨x, s⟩, rfl⟩ = ⟨⟨y, hF.transportMap q s⟩, rfl⟩ :=
  (hF.exists_monodromy_eq q s).choose_spec

/-- The transported germ is the end of the lift of a path to the étalé space. -/
theorem transportMap_eq (hF : F.IsLocallyConstant) {x y : X} {q : Path.Homotopic.Quotient x y}
    {s : F.presheaf.stalk x} {t : F.presheaf.stalk y}
    (h : hF.isCoveringMap_base.monodromy q ⟨⟨x, s⟩, rfl⟩ = ⟨⟨y, t⟩, rfl⟩) :
    hF.transportMap q s = t :=
  EtaleSpace.germ_eq (congrArg Subtype.val ((hF.monodromy_eq q s).symm.trans h))

/-- **A locally constant sheaf has a parallel transport.** -/
theorem nonempty_transport (hF : F.IsLocallyConstant) : Nonempty F.Transport :=
  ⟨{ map := hF.transportMap
     map_refl := fun x ↦ LinearMap.ext fun s ↦
        hF.transportMap_eq (congrFun hF.isCoveringMap_base.monodromy_refl _)
     map_trans := fun p q ↦ LinearMap.ext fun s ↦ hF.transportMap_eq (by
        rw [hF.isCoveringMap_base.monodromy_trans_apply, hF.monodromy_eq, hF.monodromy_eq])
     map_germ := fun U s x y hx hy γ hγ ↦ hF.transportMap_eq (hF.monodromy_eq_of_continuous γ
        (g := fun r ↦ F.presheaf.germ U (γ r) (hγ r) s)
        (EtaleSpace.continuous_mk γ.continuous fun r ↦ ⟨U, s, hγ r, .of_forall fun _ _ ↦ rfl⟩)
        (EtaleSpace.mk_germ γ.source (hγ 0) hx s) (EtaleSpace.mk_germ γ.target (hγ 1) hy s)) }⟩

end IsLocallyConstant

end Sheaf

end TopCat
