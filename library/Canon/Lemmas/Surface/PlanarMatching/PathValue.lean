/-
Values on paths glued over an open cover.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath

/-!
# Values on paths glued over an open cover
-/

section
open Set Topology unitInterval

namespace PlanarMatching.PathClass

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A property of path classes that is stable under concatenation and holds for the paths inside a
neighbourhood of one of their ends holds for every path class. -/
theorem induction_of_centred {U : X → Set X} (hU : ∀ x, U x ∈ 𝓝 x)
    {R : ∀ y z : X, Path.Homotopic.Quotient y z → Prop}
    (htrans : ∀ (a b c : X) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
      R a b p → R b c q → R a c (p.trans q))
    (hlocal : ∀ (a b : X) (p : Path a b), range p ⊆ U a ∨ range p ⊆ U b →
      R a b (Path.Homotopic.Quotient.mk p))
    {y z : X} (q : Path.Homotopic.Quotient y z) : R y z q := by
  induction q using Path.Homotopic.Quotient.ind with | mk p =>
  let S : I → Prop := fun t ↦ R (p 0) (p t) (Path.Homotopic.Quotient.mk (p.subpath 0 t))
  have step : ∀ s t : I, R (p s) (p t) (Path.Homotopic.Quotient.mk (p.subpath s t)) →
      S s → S t := by
    intro s t h hs
    have h' := htrans _ _ _ _ _ hs h
    rwa [← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩] at h'
  have hloc : IsLocallyConstant S := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (p.continuous.continuousAt.preimage_mem_nhds (hU (p t)))
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have small : ∀ a b : I, dist a t < ε → dist b t < ε → a = t ∨ b = t →
        R (p a) (p b) (Path.Homotopic.Quotient.mk (p.subpath a b)) := by
      intro a b ha hb hat
      suffices h : range (p.subpath a b) ⊆ U (p t) from
        hlocal _ _ _ (hat.imp (fun e => h.trans_eq (congrArg (fun s => U (p s)) e.symm))
          fun e => h.trans_eq (congrArg (fun s => U (p s)) e.symm))
      rw [Path.range_subpath]
      rintro - ⟨c, hc, rfl⟩
      refine hball ?_
      have hc' : (c : ℝ) ∈ uIcc (a : ℝ) b := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hc
          rw [uIcc_of_le (show (a : ℝ) ≤ b from hab)]
          exact hc
        · rw [uIcc_of_ge hab] at hc
          rw [uIcc_of_ge (show (b : ℝ) ≤ a from hab)]
          exact hc
      exact (convex_ball (t : ℝ) ε).segment_subset (x := (a : ℝ)) (y := (b : ℝ))
        ha hb (by rwa [segment_eq_uIcc])
    exact propext ⟨fun h ↦ step s t (small s t hs (by simpa using hε) (.inr rfl)) h,
      fun h ↦ step t s (small t s (by simpa using hε) hs (.inl rfl)) h⟩
  have h0 : S 0 := by
    refine hlocal _ _ _ (.inl ?_)
    simpa [Path.range_subpath] using mem_of_mem_nhds (hU (p 0))
  have h1 : S 1 := (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0)
    (mem_univ 1)).mp h0
  have hcast : ∀ (a b : X) (ha : a = y) (hb : b = z),
      R a b (Path.Homotopic.Quotient.mk (p.cast ha hb)) →
      R y z (Path.Homotopic.Quotient.mk p) := by
    rintro a b rfl rfl h
    exact h
  refine hcast _ _ p.source p.target ?_
  simpa only [S, Path.subpath_zero_one] using h1

/-- A property of path classes that is stable under concatenation and holds for paths inside the
members of an open cover holds for every path class. -/
theorem induction_of_local {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) {R : ∀ y z : X, Path.Homotopic.Quotient y z → Prop}
    (htrans : ∀ (a b c : X) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
      R a b p → R b c q → R a c (p.trans q))
    (hlocal : ∀ (i : ι) (a b : X) (p : Path a b), range p ⊆ U i →
      R a b (Path.Homotopic.Quotient.mk p))
    {y z : X} (q : Path.Homotopic.Quotient y z) : R y z q := by
  choose i hi using hcov
  exact induction_of_centred (fun x ↦ (hU (i x)).mem_nhds (hi x)) htrans
    (fun a b p hp ↦ hp.elim (hlocal (i a) a b p) (hlocal (i b) a b p)) q

end PlanarMatching.PathClass

end

section
open CategoryTheory TopologicalSpace

noncomputable section

namespace PlanarMatching

universe v v' u u'

variable {X : Type*} [TopologicalSpace X] {J : Type*} [Preorder J] {C : Type u} [Category.{v} C]

/-- A family of open sets indexed by a preorder covers the space and is directed downwards at each
point. -/
structure IsDownDirectedCover (B : J → Opens X) : Prop where
  covers : ∀ x : X, ∃ j, x ∈ B j
  directed : ∀ ⦃i j : J⦄ ⦃x : X⦄, x ∈ B i → x ∈ B j → ∃ k, k ≤ i ∧ k ≤ j ∧ x ∈ B k

/-- A functor on the fundamental groupoid with compatible isomorphisms to the values of a diagram
on open sets, through which the transport inside each of these open sets is the identity. -/
structure LocalSystemExtension (B : J → Opens X) (L : J ⥤ C) where
  /-- the functor on the fundamental groupoid -/
  functor : FundamentalGroupoid X ⥤ C
  /-- the comparison at a point of one of the open sets -/
  germ : ∀ (j : J) (x : X), x ∈ B j → (L.obj j ≅ functor.obj ⟨x⟩)
  map_germ : ∀ {i j : J} (h : i ≤ j) (x : X) (hi : x ∈ B i) (hj : x ∈ B j),
    L.map (homOfLE h) ≫ (germ j x hj).hom = (germ i x hi).hom
  germ_map : ∀ (j : J) {x y : X} (p : Path x y) (hx : x ∈ B j) (hy : y ∈ B j),
    (∀ t, p t ∈ B j) →
      (germ j x hx).hom ≫ functor.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) =
        (germ j y hy).hom

namespace LocalSystemExtension

variable {B : J → Opens X} {L L' L'' : J ⥤ C}

variable (hB : IsDownDirectedCover B)

/-! ### Construction of the extension -/

variable (L) [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)]

/-- A set of the cover around a point. -/
def index (x : X) : J :=
  (hB.covers x).choose

/-- The chosen set contains its point. -/
theorem mem_index (x : X) : x ∈ B (index hB x) :=
  (hB.covers x).choose_spec

/-- The comparison of the values of the diagram at two sets around a point. -/
def comparison {i j : J} {x : X} (hi : x ∈ B i) (hj : x ∈ B j) : L.obj i ≅ L.obj j :=
  (asIso (L.map (homOfLE (hB.directed hi hj).choose_spec.1))).symm ≪≫
    asIso (L.map (homOfLE (hB.directed hi hj).choose_spec.2.1))

/-- The comparison is computed at any smaller set around the point. -/
theorem map_comparison {i j k : J} {x : X} (hi : x ∈ B i) (hj : x ∈ B j) (hki : k ≤ i)
    (hkj : k ≤ j) (hk : x ∈ B k) :
    L.map (homOfLE hki) ≫ (comparison L hB hi hj).hom = L.map (homOfLE hkj) := by
  obtain ⟨h₁, h₂, h⟩ := (hB.directed hi hj).choose_spec
  obtain ⟨m, hmk, hm', -⟩ := hB.directed hk h
  rw [← cancel_epi (L.map (homOfLE hmk)), ← L.map_comp_assoc, ← L.map_comp,
    show homOfLE hmk ≫ homOfLE hki = homOfLE hm' ≫ homOfLE h₁ from Subsingleton.elim _ _,
    show homOfLE hmk ≫ homOfLE hkj = homOfLE hm' ≫ homOfLE h₂ from Subsingleton.elim _ _,
    L.map_comp, L.map_comp]
  simp [comparison]

/-- The stalk of the diagram at a point. -/
def stalk (x : X) : C :=
  L.obj (index hB x)

/-- The comparison of the value at a set around a point with the stalk. -/
def stalkIso {j : J} {x : X} (hx : x ∈ B j) : L.obj j ≅ stalk L hB x :=
  comparison L hB hx (mem_index hB x)

/-- The comparisons with the stalk are compatible with the maps of the diagram. -/
theorem map_stalkIso {i j : J} (h : i ≤ j) {x : X} (hi : x ∈ B i) (hj : x ∈ B j) :
    L.map (homOfLE h) ≫ (stalkIso L hB hj).hom = (stalkIso L hB hi).hom := by
  obtain ⟨k, hki, hk', hk⟩ := hB.directed hi (mem_index hB x)
  change _ ≫ (comparison L hB hj (mem_index hB x)).hom = (comparison L hB hi _).hom
  rw [← cancel_epi (L.map (homOfLE hki)), ← L.map_comp_assoc, homOfLE_comp,
    map_comparison L hB hj (mem_index hB x) (hki.trans h) hk' hk,
    map_comparison L hB hi (mem_index hB x) hki hk' hk]

/-- The comparison with the stalk, computed at a smaller set around the point. -/
theorem stalkIso_hom_eq {k j : J} (h : k ≤ j) {x : X} (hk : x ∈ B k) (hj : x ∈ B j) :
    (stalkIso L hB hj).hom = inv (L.map (homOfLE h)) ≫ (stalkIso L hB hk).hom := by
  rw [IsIso.eq_inv_comp, map_stalkIso]

variable (c : C)

/-- The total space of the maps from an object to the stalks. -/
def EtaleSpace : Type _ :=
  Σ x : X, c ⟶ stalk L hB x

/-- The projection of the total space. -/
def proj (e : EtaleSpace L hB c) : X :=
  e.1

/-- The section over a set given by a map to the value of the diagram there. -/
def etaleSection (j : J) (f : c ⟶ L.obj j) (x : B j) : EtaleSpace L hB c :=
  ⟨x.1, f ≫ (stalkIso L hB x.2).hom⟩

/-- The topology generated by the sections over the members of the cover. -/
instance : TopologicalSpace (EtaleSpace L hB c) :=
  ⨆ (j : J) (f : c ⟶ L.obj j), TopologicalSpace.coinduced (etaleSection L hB c j f) inferInstance

/-- A set in the total space is open when its preimage under every section is. -/
theorem isOpen_iff {s : Set (EtaleSpace L hB c)} :
    IsOpen s ↔ ∀ (j : J) (f : c ⟶ L.obj j), IsOpen (etaleSection L hB c j f ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- The sections are continuous. -/
theorem continuous_etaleSection (j : J) (f : c ⟶ L.obj j) :
    Continuous (etaleSection L hB c j f) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff L hB c).mp hs j f

/-- The projection of the total space is continuous. -/
theorem continuous_proj : Continuous (proj L hB c) :=
  continuous_def.mpr fun _ hs ↦
    (isOpen_iff L hB c).mpr fun _ _ ↦ hs.preimage continuous_subtype_val

/-- The image of a section is open. -/
theorem isOpen_range_etaleSection (j : J) (f : c ⟶ L.obj j) :
    IsOpen (Set.range (etaleSection L hB c j f)) := by
  refine (isOpen_iff L hB c).mpr fun i g ↦ isOpen_iff_forall_mem_open.mpr ?_
  rintro ⟨x, hi⟩ ⟨⟨y, hj⟩, h⟩
  obtain rfl : y = x := congrArg Sigma.fst h
  obtain ⟨k, hki, hkj, hk⟩ := hB.directed hi hj
  refine ⟨Subtype.val ⁻¹' ((B k : Set X) ∩ B j), ?_,
    ((B k).isOpen.inter (B j).isOpen).preimage continuous_subtype_val, ⟨hk, hj⟩⟩
  rintro ⟨z, hzi⟩ ⟨hzk, hzj⟩
  have hfg : f ≫ inv (L.map (homOfLE hkj)) = g ≫ inv (L.map (homOfLE hki)) := by
    have h' : f ≫ (stalkIso L hB hj).hom = g ≫ (stalkIso L hB hi).hom :=
      eq_of_heq (Sigma.mk.inj h).2
    rw [stalkIso_hom_eq L hB hkj hk hj, stalkIso_hom_eq L hB hki hk hi, ← Category.assoc,
      ← Category.assoc] at h'
    exact (cancel_mono _).mp h'
  refine ⟨⟨z, hzj⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  change f ≫ (stalkIso L hB hzj).hom = g ≫ (stalkIso L hB hzi).hom
  rw [stalkIso_hom_eq L hB hkj hzk hzj, stalkIso_hom_eq L hB hki hzk hzi, reassoc_of% hfg]

/-- The total space is a covering space. -/
theorem isCoveringMap_proj : IsCoveringMap (proj L hB c) := by
  intro x
  obtain ⟨j, hj⟩ := hB.covers x
  let _ : TopologicalSpace (c ⟶ L.obj j) := ⊥
  have : DiscreteTopology (c ⟶ L.obj j) := ⟨rfl⟩
  let H : proj L hB c ⁻¹' (B j : Set X) ≃ ↥(B j) × (c ⟶ L.obj j) :=
    { toFun e := (⟨e.1.1, e.2⟩, e.1.2 ≫ (stalkIso L hB (show e.1.1 ∈ B j from e.2)).inv)
      invFun q := ⟨etaleSection L hB c j q.2 q.1, q.1.2⟩
      left_inv e := by
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
        simp [etaleSection]
      right_inv q := Prod.ext rfl (by
        change ((etaleSection L hB c j q.2 q.1).2 ≫ _) = q.2
        simp [etaleSection]) }
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := (c ⟶ L.obj j))
    ⟨inferInstance, _, hj, (B j).isOpen, (B j).isOpen.preimage (continuous_proj L hB c),
      ⟨H, ?_, ?_⟩, fun _ ↦ rfl⟩
  · refine Continuous.prodMk (((continuous_proj L hB c).comp continuous_subtype_val).subtype_mk _)
      (continuous_discrete_rng.mpr fun f ↦ ?_)
    convert (isOpen_range_etaleSection L hB c j f).preimage continuous_subtype_val using 1
    ext ⟨⟨y, g⟩, hy⟩
    refine ⟨fun h ↦ ⟨⟨y, hy⟩, Sigma.ext rfl (heq_of_eq ?_)⟩, ?_⟩
    · rw [← show g ≫ (stalkIso L hB hy).inv = f from h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id g))
    · rintro ⟨⟨z, hz⟩, hzg⟩
      obtain rfl : z = y := congrArg Sigma.fst hzg
      change g ≫ (stalkIso L hB hz).inv = f
      rw [← eq_of_heq (Sigma.mk.inj hzg).2]
      simp
  · refine continuous_prod_of_discrete_right.mpr fun f ↦ ?_
    exact (continuous_etaleSection L hB c j f).subtype_mk _

variable {x y z : X}

/-- The element of a fibre given by a map to the stalk. -/
def fiberMk (f : c ⟶ stalk L hB x) : proj L hB c ⁻¹' {x} :=
  ⟨⟨x, f⟩, rfl⟩

/-- The map to the stalk given by an element of a fibre. -/
def fiberVal (e : proj L hB c ⁻¹' {x}) : c ⟶ stalk L hB x :=
  e.1.2 ≫ eqToHom (congrArg (stalk L hB) e.2)

omit [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)] in
/-- A map to the stalk is the value of the fibre element it gives. -/
theorem fiberVal_mk (f : c ⟶ stalk L hB x) : fiberVal L hB c (fiberMk L hB c f) = f :=
  (congrArg (f ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id f)

omit [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)] in
/-- A fibre element is given by its value. -/
theorem fiberMk_val (e : proj L hB c ⁻¹' {x}) : fiberMk L hB c (fiberVal L hB c e) = e := by
  obtain ⟨⟨a, f⟩, h⟩ := e
  obtain rfl : a = x := h
  exact congrArg (fiberMk L hB c) (fiberVal_mk L hB c f)

/-- The transport of maps to the stalks along a path class. -/
def transport (γ : Path.Homotopic.Quotient x y) (f : c ⟶ stalk L hB x) : c ⟶ stalk L hB y :=
  fiberVal L hB c ((isCoveringMap_proj L hB c).monodromy γ (fiberMk L hB c f))

/-- Transport along a constant path is the identity. -/
theorem transport_refl (f : c ⟶ stalk L hB x) :
    transport L hB c (Path.Homotopic.Quotient.refl x) f = f := by
  rw [transport, (isCoveringMap_proj L hB c).monodromy_refl]
  exact fiberVal_mk L hB c f

/-- Transport along a composite is the composite of transports. -/
theorem transport_trans (γ : Path.Homotopic.Quotient x y) (γ' : Path.Homotopic.Quotient y z)
    (f : c ⟶ stalk L hB x) :
    transport L hB c (γ.trans γ') f = transport L hB c γ' (transport L hB c γ f) := by
  simp only [transport, fiberMk_val, IsCoveringMap.monodromy_trans_apply]

/-- Transport inside one of the open sets is the identity in terms of the comparisons. -/
theorem transport_mk {j : J} (p : Path x y) (hx : x ∈ B j) (hy : y ∈ B j)
    (hp : ∀ t, p t ∈ B j) (f : c ⟶ L.obj j) :
    transport L hB c (Path.Homotopic.Quotient.mk p) (f ≫ (stalkIso L hB hx).hom) =
      f ≫ (stalkIso L hB hy).hom := by
  let Γ : C(unitInterval, EtaleSpace L hB c) :=
    ⟨fun t ↦ etaleSection L hB c j f ⟨p t, hp t⟩,
      (continuous_etaleSection L hB c j f).comp (p.continuous.subtype_mk _)⟩
  have hends : ∀ a, ∀ ha : a ∈ B j, ∀ b, ∀ hb : b ∈ B j, a = b →
      etaleSection L hB c j f ⟨a, ha⟩ = etaleSection L hB c j f ⟨b, hb⟩ := by
    rintro a ha _ _ rfl
    rfl
  have hlift : Γ = (isCoveringMap_proj L hB c).liftPath p
      (⟨x, f ≫ (stalkIso L hB hx).hom⟩ : EtaleSpace L hB c) p.source :=
    ((isCoveringMap_proj L hB c).eq_liftPath_iff' _).mpr
      ⟨rfl, hends _ (hp 0) _ hx p.source⟩
  have : (isCoveringMap_proj L hB c).monodromy (Path.Homotopic.Quotient.mk p)
      (fiberMk L hB c (f ≫ (stalkIso L hB hx).hom)) =
        fiberMk L hB c (f ≫ (stalkIso L hB hy).hom) :=
    Subtype.ext ((congrArg (· 1) hlift).symm.trans (hends _ (hp 1) _ hy p.target))
  rw [transport, this, fiberVal_mk]

/-- Precomposition of maps to the stalks is continuous. -/
theorem continuous_precomp {c' : C} (g : c' ⟶ c) :
    Continuous (Y := EtaleSpace L hB c') fun e : EtaleSpace L hB c ↦
      (⟨e.1, g ≫ e.2⟩ : EtaleSpace L hB c') := by
  refine continuous_def.mpr fun s hs ↦ (isOpen_iff L hB c).mpr fun j f ↦ ?_
  convert (isOpen_iff L hB c').mp hs j (g ≫ f) using 1
  ext x
  change (⟨x.1, g ≫ f ≫ _⟩ : EtaleSpace L hB c') ∈ s ↔
    (⟨x.1, (g ≫ f) ≫ _⟩ : EtaleSpace L hB c') ∈ s
  rw [Category.assoc]

/-- Transport commutes with precomposition. -/
theorem transport_precomp {c' : C} (g : c' ⟶ c) (γ : Path.Homotopic.Quotient x y)
    (f : c ⟶ stalk L hB x) :
    transport L hB c' γ (g ≫ f) = g ≫ transport L hB c γ f := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  let Φ : EtaleSpace L hB c → EtaleSpace L hB c' := fun e ↦ ⟨e.1, g ≫ e.2⟩
  let Γ := (isCoveringMap_proj L hB c).liftPath p (⟨x, f⟩ : EtaleSpace L hB c) p.source
  have hlift : (⟨Φ ∘ Γ, (continuous_precomp L hB c g).comp Γ.continuous⟩ :
      C(unitInterval, EtaleSpace L hB c')) = (isCoveringMap_proj L hB c').liftPath p
        (⟨x, g ≫ f⟩ : EtaleSpace L hB c') p.source :=
    ((isCoveringMap_proj L hB c').eq_liftPath_iff' _).mpr
      ⟨(isCoveringMap_proj L hB c).liftPath_lifts _ _ _,
        congrArg Φ ((isCoveringMap_proj L hB c).liftPath_zero _ _ _)⟩
  have hval : ∀ e : proj L hB c ⁻¹' {y},
      fiberVal L hB c' ⟨Φ e.1, e.2⟩ = g ≫ fiberVal L hB c e :=
    fun e ↦ Category.assoc _ _ _
  have : (isCoveringMap_proj L hB c').monodromy (Path.Homotopic.Quotient.mk p)
      (fiberMk L hB c' (g ≫ f)) = ⟨Φ ((isCoveringMap_proj L hB c).monodromy
        (Path.Homotopic.Quotient.mk p) (fiberMk L hB c f)).1,
          ((isCoveringMap_proj L hB c).monodromy _ (fiberMk L hB c f)).2⟩ :=
    Subtype.ext (congrArg (· 1) hlift).symm
  rw [transport, this, hval, transport]

/-- A diagram of isomorphisms on a directed cover extends to the fundamental groupoid. -/
def extend : LocalSystemExtension B L where
  functor :=
    { obj x := stalk L hB x.as
      map {x y} γ := transport L hB _ γ (𝟙 _)
      map_id x := transport_refl L hB _ _
      map_comp {x y z} γ γ' := by
        rw [show (γ ≫ γ' : x ⟶ z) = Path.Homotopic.Quotient.trans γ γ' from rfl, transport_trans,
          ← transport_precomp, Category.comp_id] }
  germ j x hx := stalkIso L hB hx
  map_germ h x hi hj := map_stalkIso L hB h hi hj
  germ_map j x y p hx hy hp := by
    change (stalkIso L hB hx).hom ≫ transport L hB _ _ (𝟙 _) = _
    rw [← transport_precomp, Category.comp_id, ← Category.id_comp (stalkIso L hB hx).hom,
      transport_mk L hB _ p hx hy hp, Category.id_comp]

end LocalSystemExtension

end PlanarMatching

end

end

noncomputable section

open Set Topology CategoryTheory TopologicalSpace
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {G : Type*} [Group G]

/-- A member of the refinement: a path connected open subset of one member of the cover with a
point, whose loops are null-homotopic in that member. -/
private structure SmallSet (U : ι → Set X) where
  index : ι
  opens : Opens X
  isPathConnected : IsPathConnected (opens : Set X)
  subset : (opens : Set X) ⊆ U index
  centre : X
  centre_mem : centre ∈ opens
  loops : ∀ (a : U index) (l : Path a a), (∀ t, (l t : X) ∈ opens) → l.Homotopic (Path.refl a)

namespace SmallSet

variable {U : ι → Set X}

/-- Small sets are ordered by inclusion. -/
private instance : Preorder (SmallSet U) := Preorder.lift SmallSet.opens

/-- Small sets form a basis at each point of each member. -/
private lemma exists_of_mem [LocallyPathConnectedSpace X] (hU : ∀ i, IsOpen (U i))
    (hsmall : ∀ i (x : U i), ∃ V ∈ 𝓝 x, ∀ (a : U i) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    {i : ι} {x : X} (hx : x ∈ U i) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ j : SmallSet U, j.index = i ∧ x ∈ j.opens ∧ (j.opens : Set X) ⊆ W := by
  obtain ⟨V, hV, hloops⟩ := hsmall i ⟨x, hx⟩
  have hmem : Subtype.val '' V ∩ W ∈ 𝓝 x :=
    Filter.inter_mem ((hU i).isOpenMap_subtype_val.image_mem_nhds hV) hW
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hmem
  refine ⟨⟨i, ⟨pathComponentIn O x, hOo.pathComponentIn x⟩,
    isPathConnected_pathComponentIn hxO, fun y hy => ?_, x, mem_pathComponentIn_self hxO,
    fun a l hl => hloops a l fun t => ?_⟩, rfl, mem_pathComponentIn_self hxO, fun y hy => ?_⟩
  · obtain ⟨z, -, rfl⟩ := (hO (pathComponentIn_subset hy)).1
    exact z.2
  · obtain ⟨z, hz, hzl⟩ := (hO (pathComponentIn_subset (hl t))).1
    exact Subtype.ext hzl ▸ hz
  · exact (hO (pathComponentIn_subset hy)).2

variable (j : SmallSet U)

/-- A path from the centre inside the small set. -/
private def spoke {x : X} (hx : x ∈ j.opens) :
    Path (⟨j.centre, j.subset j.centre_mem⟩ : U j.index) ⟨x, j.subset hx⟩ where
  toFun t := ⟨(j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath t,
    j.subset ((j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath_mem t)⟩
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- A spoke stays in its small set. -/
private lemma spoke_mem {x : X} (hx : x ∈ j.opens) (t : I) : (j.spoke hx t : X) ∈ j.opens :=
  (j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath_mem t

/-- Paths in a small set with the same ends are homotopic in the member. -/
private lemma mk_eq_of_mem {a b : U j.index} (p q : Path a b) (hp : ∀ t, (p t : X) ∈ j.opens)
    (hq : ∀ t, (q t : X) ∈ j.opens) :
      Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have h : Path.Homotopic.Quotient.mk (p.trans q.symm) = Path.Homotopic.Quotient.mk
      (Path.refl a) := by
    refine Path.Homotopic.Quotient.eq.2 (j.loops a _ fun t => ?_)
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  calc Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk p).trans
    (Path.Homotopic.Quotient.mk q).symm).trans (Path.Homotopic.Quotient.mk q) := by
        simp [Path.Homotopic.Quotient.trans_assoc]
    _ = Path.Homotopic.Quotient.mk q := by
        rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, h,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

end SmallSet

/-- Values on the path classes of the members of an open cover that agree on shared paths extend
to the path classes of the space. -/
theorem exists_pathValue_of_cover [LocallyPathConnectedSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hsmall : ∀ i (x : U i), ∃ V ∈ 𝓝 x, ∀ (a : U i) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (Φ : ∀ i (a b : U i), Quotient a b → G)
    (hΦ : ∀ i (a b c : U i) (γ : Quotient a b) (δ : Quotient b c),
      Φ i a c (γ.trans δ) = Φ i b c δ * Φ i a b γ)
    (hagree : ∀ i k (a b : U i) (a' b' : U k) (p : Path a b) (q : Path a' b'),
      (∀ t, (p t : X) = q t) → Φ i a b (mk p) = Φ k a' b' (mk q)) :
    ∃ Ψ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      ∀ i (a b : U i) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ i a b γ := by
  classical
  let B : SmallSet U → Opens X := SmallSet.opens
  have hB : IsDownDirectedCover B :=
    { covers := fun x => by
        obtain ⟨i, hi⟩ := hcov x
        obtain ⟨j, -, hj, -⟩ := SmallSet.exists_of_mem hU hsmall hi Filter.univ_mem
        exact ⟨j, hj⟩
      directed := fun j k x hj hk => by
        obtain ⟨l, -, hl, hsub⟩ := SmallSet.exists_of_mem hU hsmall (j.subset hj)
          (Filter.inter_mem (j.opens.isOpen.mem_nhds hj) (k.opens.isOpen.mem_nhds hk))
        exact ⟨l, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2, hl⟩ }
  -- the value from the centre of a small set
  let g : ∀ (j : SmallSet U) {x : X}, x ∈ j.opens → G := fun j x hx =>
    Φ j.index _ _ (mk (j.spoke hx))
  have hstep : ∀ (j : SmallSet U) (a b : U j.index) (p : Path a b)
      (hp : ∀ t, (p t : X) ∈ j.opens) (ha : (a : X) ∈ j.opens) (hb : (b : X) ∈ j.opens),
      Φ j.index a b (mk p) * g j ha = g j hb := by
    intro j a b p hp ha hb
    show _ * Φ j.index _ _ (mk (j.spoke ha)) = Φ j.index _ _ (mk (j.spoke hb))
    rw [← hΦ, ← Path.Homotopic.Quotient.mk_trans,
      j.mk_eq_of_mem _ (j.spoke hb) (fun t => ?_) (j.spoke_mem hb)]
    rw [Path.trans_apply]
    split_ifs
    · exact j.spoke_mem ha _
    · exact hp _
  -- the diagram: from the centre of a smaller set to that of a larger one
  have hle : ∀ {j k : SmallSet U} (h : j ≤ k) {x : X} (hx : x ∈ j.opens),
      g j hx * g k (h j.centre_mem) = g k (h hx) := by
    intro j k h x hx
    let q : Path (⟨j.centre, k.subset (h j.centre_mem)⟩ : U k.index) ⟨x, k.subset (h hx)⟩ :=
      { toFun := fun t => ⟨(j.spoke hx t : X), k.subset (h (j.spoke_mem hx t))⟩
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    have hq : g j hx = Φ k.index _ _ (mk q) := hagree _ _ _ _ _ _ _ _ fun t => rfl
    rw [hq]
    exact hstep k _ _ q (fun t => h (j.spoke_mem hx t)) _ _
  have hself : ∀ j : SmallSet U, g j j.centre_mem = 1 := fun j =>
    mul_eq_left.1 (hle (le_refl j) j.centre_mem)
  let L : SmallSet U ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star G
      map := fun {j k} h => (g k (leOfHom h j.centre_mem))⁻¹
      map_id := fun j => inv_eq_one.2 (hself j)
      map_comp := fun {j k l} h h' => by
        show (g l (leOfHom (h ≫ h') j.centre_mem))⁻¹ =
          (g l (leOfHom h' k.centre_mem))⁻¹ * (g k (leOfHom h j.centre_mem))⁻¹
        rw [← mul_inv_rev, hle (leOfHom h') (leOfHom h j.centre_mem)] }
  have : ∀ {j k : SmallSet U} (h : j ⟶ k), IsIso (L.map h) := fun h => inferInstance
  let E := LocalSystemExtension.extend L hB
  -- germs, corrected by the value from the centre of the chosen set
  let k : X → SmallSet U := fun x => (hB.covers x).choose
  have hk : ∀ x, x ∈ (k x).opens := fun x => (hB.covers x).choose_spec
  have hkey : ∀ (j : SmallSet U) (x : X) (hx : x ∈ j.opens),
      g (k x) (hk x) * (E.germ j x hx).hom = g j hx := by
    intro j x hx
    obtain ⟨l, hlj, hlk, hl⟩ := hB.directed hx (hk x)
    have h := LocalSystemExtension.map_comparison L hB hx (hk x) hlj hlk hl
    rw [SingleObj.comp_as_mul] at h
    rw [show (E.germ j x hx).hom = (LocalSystemExtension.comparison L hB hx (hk x)).hom from rfl,
      eq_mul_inv_of_mul_eq h]
    show g (k x) (hk x) * ((g (k x) (hlk l.centre_mem))⁻¹ * ((g j (hlj l.centre_mem))⁻¹)⁻¹) = _
    rw [← mul_assoc, ← hle hlk hl, ← hle hlj hl]
    group
  let Ψ : ∀ a b : X, Quotient a b → G := fun a b γ =>
    g (k b) (hk b) * E.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) γ * (g (k a) (hk a))⁻¹
  have hΨ : ∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
      Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ := by
    intro a b c γ δ
    have h := E.functor.map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) γ δ
    show g (k c) (hk c) * E.functor.map (X := ⟨a⟩) (Y := ⟨c⟩) (γ.trans δ) * _ = _
    rw [show E.functor.map (X := ⟨a⟩) (Y := ⟨c⟩) (γ.trans δ) =
      E.functor.map (X := ⟨b⟩) (Y := ⟨c⟩) δ * E.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) γ from h]
    simp only [Ψ]
    group
  refine ⟨Ψ, hΨ, fun i a b γ => ?_⟩
  refine PathClass.induction_of_local (X := U i)
    (U := fun j : {j : SmallSet U // j.index = i} => Subtype.val ⁻¹' (j.1.opens : Set X))
    (fun j => j.1.opens.isOpen.preimage continuous_subtype_val) (fun y => ?_)
    (R := fun a b γ => Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ i a b γ)
    (fun a b c p q hp hq => ?_) (fun j a b p hp => ?_) γ
  · obtain ⟨j, hj, hy, -⟩ := SmallSet.exists_of_mem hU hsmall y.2 Filter.univ_mem
    exact ⟨⟨j, hj⟩, hy⟩
  · induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← Path.Homotopic.Quotient.mk_map] at hp hq
    rw [hΦ, ← hp, ← hq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    exact hΨ _ _ _ _ _
  · obtain ⟨j, rfl⟩ := j
    have hmem : ∀ t, (p t : X) ∈ j.opens := fun t => hp ⟨t, rfl⟩
    have ha : (a : X) ∈ j.opens := by simpa using hmem 0
    have hb : (b : X) ∈ j.opens := by simpa using hmem 1
    have h := E.germ_map j (p.map continuous_subtype_val) ha hb hmem
    rw [SingleObj.comp_as_mul] at h
    rw [← Path.Homotopic.Quotient.mk_map]
    show g (k b) (hk b) *
      E.functor.map (X := ⟨(a : X)⟩) (Y := ⟨(b : X)⟩) (mk (p.map continuous_subtype_val)) *
        (g (k a) (hk a))⁻¹ = _
    rw [eq_mul_inv_of_mul_eq h, ← mul_assoc, hkey j _ hb, mul_assoc, ← mul_inv_rev, hkey j _ ha,
      mul_inv_eq_iff_eq_mul]
    exact (hstep j a b p hmem ha hb).symm

/-- Values on the path classes of two open sets covering the space that agree on the paths in
their intersection extend to the path classes of the space. -/
theorem exists_pathValue_of_two_open [LocallyPathConnectedSpace X] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hsA : ∀ x : A, ∃ V ∈ 𝓝 x, ∀ (a : A) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (hsB : ∀ x : B, ∃ V ∈ 𝓝 x, ∀ (a : B) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (Φ : ∀ a b : A, Quotient a b → G)
    (hΦ : ∀ (a b c : A) (γ : Quotient a b) (δ : Quotient b c),
      Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ)
    (Φ' : ∀ a b : B, Quotient a b → G)
    (hΦ' : ∀ (a b c : B) (γ : Quotient a b) (δ : Quotient b c),
      Φ' a c (γ.trans δ) = Φ' b c δ * Φ' a b γ)
    (hagree : ∀ (a b : A) (a' b' : B) (p : Path a b) (q : Path a' b'),
      (∀ t, (p t : X) = q t) → Φ a b (mk p) = Φ' a' b' (mk q)) :
    ∃ Ψ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : A) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ a b γ) ∧
      ∀ (a b : B) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ' a b γ := by
  let U : Bool → Set X := fun i => match i with | true => A | false => B
  have hsame : ∀ {S : Set X} (Φ₀ : ∀ a b : S, Quotient a b → G) (a b a' b' : S) (p : Path a b)
      (q : Path a' b'), (∀ t, (p t : X) = q t) → Φ₀ a b (mk p) = Φ₀ a' b' (mk q) := by
    intro S Φ₀ a b a' b' p q h
    obtain rfl : a = a' := Subtype.ext (by simpa using h 0)
    obtain rfl : b = b' := Subtype.ext (by simpa using h 1)
    rw [show p = q from Path.ext (funext fun t => Subtype.ext (h t))]
  obtain ⟨Ψ, h₁, h₂⟩ := exists_pathValue_of_cover (U := U)
    (fun i => match i with | true => hA | false => hB)
    (fun x => (hcov x).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    (fun i => match i with | true => hsA | false => hsB)
    (fun i => match i with | true => Φ | false => Φ')
    (fun i => match i with | true => hΦ | false => hΦ')
    (fun i k => match i, k with
      | true, true => hsame Φ
      | true, false => hagree
      | false, true => fun a b a' b' p q h => (hagree a' b' a b q p fun t => (h t).symm).symm
      | false, false => hsame Φ')
  exact ⟨Ψ, h₁, h₂ true, h₂ false⟩

end PlanarMatching

end
