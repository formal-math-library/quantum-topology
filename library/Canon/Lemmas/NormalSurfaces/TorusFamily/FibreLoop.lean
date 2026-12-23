/-
Fibres of a Seifert fibred space with or without boundary as classes of loops.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.Topology.CirclePower

/-!
# The fibres as loops

In a fibred solid torus the orbit maps `θ ↦ θ • x` of all points are carried to one another by
the paths of the torus, and two fibred solid tori give the same orbit classes up to sign.  Hence
every path carries the orbit class of its first point to that of its last, up to sign.  A
parametrised fibre has a power other than zero that is an orbit class.  So fibres along a path
have powers that correspond.  The space may have a boundary, and the fibred solid tori may be
closed.

## Main results

* `NormalSurfaces.TorusFamily.exists_zpow_fibre_eq_zpow_fibre`: fibres along a path have powers
  that correspond.
-/

open Set Topology FundamentalGroup Manifold3
open NormalSurfaces.SeifertClass (mapOfEq_mapOfEq mapOfEq_congr mulEquivOfPath_mapOfEq
  mapOfEq_positiveGenerator_of_injective)
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusFamily

variable {M : Type*} [TopologicalSpace M]

/-- A fibred solid torus of a fibration: a union of fibres with coordinates in which they are the
orbits. -/
structure FibreModel (S : SeifertFibration M) where
  /-- The solid torus. -/
  carrier : Set M
  /-- The first invariant. -/
  p : ℤ
  /-- The second invariant. -/
  q : ℤ
  /-- The coordinates. -/
  coord : carrier ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle
  /-- The invariants are coprime. -/
  isCoprime : IsCoprime p q
  /-- The second invariant is not zero. -/
  q_ne_zero : q ≠ 0
  /-- The solid torus is a union of fibres. -/
  saturated : ∀ a ∈ carrier, ∀ b, S.fibres.r a b → b ∈ carrier
  /-- The fibres are the orbits. -/
  rel_iff : ∀ a b : carrier, S.fibres.r a b ↔ ∃ θ, coord b = solidTorusAct p q θ (coord a)

variable {S : SeifertFibration M}

/-- Every point is inside a fibred solid torus. -/
theorem exists_fibreModel (S : SeifertFibration M) (x : M) :
    ∃ K : FibreModel S, x ∈ interior K.carrier := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds x
  exact ⟨⟨N, p, q, e, hpq, hq, hsat, fun a b => (he a b).trans fibredSolidTorus_rel_iff⟩,
    subset_interior_iff_mem_nhdsSet.2 hN (S.fibres.refl x)⟩

namespace FibreModel

variable (K : FibreModel S)

/-- The orbit map of a point of the solid torus. -/
def loop (y : K.carrier) : C(Circle, M) :=
  ⟨fun θ => K.coord.symm (solidTorusAct K.p K.q θ (K.coord y)), continuous_subtype_val.comp
    (K.coord.symm.continuous.comp
      ((continuous_solidTorusAct K.p K.q).comp (continuous_id.prodMk continuous_const)))⟩

theorem loop_one (y : K.carrier) : K.loop y 1 = y := by
  show ((K.coord.symm (solidTorusAct K.p K.q 1 (K.coord y)) : K.carrier) : M) = y
  rw [solidTorusAct_one, K.coord.symm_apply_apply]

/-- The orbit is the fibre. -/
theorem range_loop (y : K.carrier) : range (K.loop y) = {z | S.fibres.r y z} := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    exact (K.rel_iff y _).2 ⟨θ, K.coord.apply_symm_apply _⟩
  · intro hz
    obtain ⟨θ, hθ⟩ := (K.rel_iff y ⟨z, K.saturated _ y.2 z hz⟩).1 hz
    exact ⟨θ, congrArg Subtype.val (K.coord.symm_apply_eq.2 hθ.symm)⟩

/-- Off the core the orbit map is injective. -/
theorem injective_loop {y : K.carrier} (hy : ((K.coord y).1 : ℂ) ≠ 0) :
    Function.Injective (K.loop y) := fun _ _ h =>
  solidTorusAct_injective K.isCoprime hy (K.coord.symm.injective (Subtype.ext h))

/-- The class of the orbit map at a point. -/
def loopClass (y : K.carrier) {x : M} (hy : (y : M) = x) : FundamentalGroup M x :=
  mapOfEq (K.loop y) ((K.loop_one y).trans hy) (Circle.positiveGenerator 1)

/-- The orbit maps along a path of the solid torus have one class. -/
theorem mulEquivOfPath_loopClass {x x' : M} (Γ : Path x x') (h : ∀ t, Γ t ∈ K.carrier) :
    fundamentalGroupMulEquivOfPath Γ
        (K.loopClass ⟨Γ 0, h 0⟩ Γ.source) = K.loopClass ⟨Γ 1, h 1⟩ Γ.target := by
  let F : C(Circle × I, M) :=
    ⟨fun z => K.coord.symm (solidTorusAct K.p K.q z.1 (K.coord ⟨Γ z.2, h z.2⟩)),
      continuous_subtype_val.comp (K.coord.symm.continuous.comp
        ((continuous_solidTorusAct K.p K.q).comp (continuous_fst.prodMk (K.coord.continuous.comp
          ((Γ.continuous.comp continuous_snd).subtype_mk _)))))⟩
  let inc : I → C(Circle, Circle × I) := fun t =>
    (ContinuousMap.id Circle).prodMk (.const Circle t)
  have hF : ∀ t, F ((1 : Circle), t) = Γ t := fun t => K.loop_one ⟨Γ t, h t⟩
  let c : Path ((1 : Circle), (0 : I)) (1, 1) :=
    { toFun := fun t => (1, t), source' := rfl, target' := rfl }
  have hinc : ∀ t, inc t (1 : Circle) = ((1 : Circle), t) := fun _ => rfl
  have hsq : fundamentalGroupMulEquivOfPath c
      (mapOfEq (inc 0) (hinc 0) (Circle.positiveGenerator 1)) =
        mapOfEq (inc 1) (hinc 1) (Circle.positiveGenerator 1) := by
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let pr : C(Circle × I, Circle) := ⟨Prod.fst, continuous_fst⟩
    have hinj : Function.Injective (FundamentalGroup.map pr ((1 : Circle), (1 : I))) :=
      fun γ δ hγδ => by
        rw [← Path.Homotopic.prod_projLeft_projRight γ,
          ← Path.Homotopic.prod_projLeft_projRight δ]
        exact congrArg₂ Path.Homotopic.prod hγδ (Subsingleton.elim _ _)
    have hpr : ∀ (t : I) (ht : pr ((1 : Circle), t) = 1),
        mapOfEq pr ht (mapOfEq (inc t) (hinc t) (Circle.positiveGenerator 1)) =
          Circle.positiveGenerator 1 := fun t ht => by
      rw [mapOfEq_mapOfEq pr (inc t) (hinc t) ht]
      refine (mapOfEq_congr (g := ContinuousMap.id Circle) rfl _ rfl _).trans ?_
      rw [SeifertClass.mapOfEq_rfl]
      exact map_id_apply _ _
    refine hinj ?_
    refine (SeifertClass.mapOfEq_rfl pr _).symm.trans (Eq.trans ?_ (SeifertClass.mapOfEq_rfl pr _))
    refine (mulEquivOfPath_mapOfEq pr (x := (1 : Circle)) (y := (1 : Circle)) rfl rfl c
      (Path.refl 1) (fun _ => rfl) _).symm.trans ?_
    exact (fundamentalGroupMulEquivOfPath_refl _).trans ((hpr 0 rfl).trans (hpr 1 rfl).symm)
  have key := mulEquivOfPath_mapOfEq F (x := x) (y := x') ((hF 0).trans Γ.source)
    ((hF 1).trans Γ.target) c Γ (fun t => (hF t).symm)
    (mapOfEq (inc 0) (hinc 0) (Circle.positiveGenerator 1))
  rw [hsq, mapOfEq_mapOfEq F (inc 0) (hinc 0) ((hF 0).trans Γ.source),
    mapOfEq_mapOfEq F (inc 1) (hinc 1) ((hF 1).trans Γ.target)] at key
  exact key

end FibreModel

/-- The class `d` at `x` is an orbit class of a fibred solid torus round `x`, up to sign. -/
def IsOrbitClass (S : SeifertFibration M) {x : M} (d : FundamentalGroup M x) : Prop :=
  ∃ (K : FibreModel S) (hx : x ∈ interior K.carrier),
    d = K.loopClass ⟨x, interior_subset hx⟩ rfl ∨ d = (K.loopClass ⟨x, interior_subset hx⟩ rfl)⁻¹

/-- A map of the circle into a parametrised fibre is the parametrisation after a map of the
circle. -/
theorem exists_factor {g o : C(Circle, M)} [T2Space M] (hg : Function.Injective g)
    (ho : range o ⊆ range g) : ∃ s : C(Circle, Circle), ∀ θ, g (s θ) = o θ := by
  let e : Circle ≃ₜ range g :=
    (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  exact ⟨⟨fun θ => e.symm ⟨o θ, ho ⟨θ, rfl⟩⟩,
    e.symm.continuous.comp (o.continuous.subtype_mk _)⟩,
    fun θ => congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- Two fibred solid tori give one orbit class at a point off both cores. -/
theorem loopClass_eq_or_inv_of_ne_zero [T2Space M] (K K' : FibreModel S) {y : K.carrier}
    {y' : K'.carrier} {x : M} (hy : (y : M) = x) (hy' : (y' : M) = x)
    (h0 : ((K.coord y).1 : ℂ) ≠ 0) (h0' : ((K'.coord y').1 : ℂ) ≠ 0) :
    K.loopClass y hy = K'.loopClass y' hy' ∨ K.loopClass y hy = (K'.loopClass y' hy')⁻¹ := by
  obtain ⟨s, hs⟩ := exists_factor (o := K.loop y) (K'.injective_loop h0')
    (by rw [K.range_loop, K'.range_loop, hy, hy'])
  have hsi : Function.Injective s := fun θ η hθ => K.injective_loop h0 (by rw [← hs, ← hs, hθ])
  have hs1 : s 1 = 1 := K'.injective_loop h0' (by rw [hs, K.loop_one, K'.loop_one, hy, hy'])
  have key : K.loopClass y hy = mapOfEq (K'.loop y') ((K'.loop_one y').trans hy')
      (mapOfEq s hs1 (Circle.positiveGenerator 1)) :=
    (mapOfEq_congr (ContinuousMap.ext fun θ => (hs θ).symm) _ _ _).trans
      (mapOfEq_mapOfEq _ s hs1 _ _).symm
  rcases mapOfEq_positiveGenerator_of_injective s hsi hs1 with h | h
  · exact .inl (key.trans (by rw [h]; rfl))
  · exact .inr (key.trans (by rw [h, map_inv]; rfl))

/-- Every nonempty open set inside a solid torus has a point off the core. -/
theorem FibreModel.exists_mem_ne_zero (K : FibreModel S) {U : Set M} (hU : IsOpen U)
    (hUK : U ⊆ K.carrier) (hne : U.Nonempty) :
    ∃ (z : M) (hz : z ∈ U), ((K.coord ⟨z, hUK hz⟩).1 : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨z, hz⟩ := hne
  set w := K.coord ⟨z, hUK hz⟩
  have hw : (w.1 : ℂ) = 0 := h z hz
  let f : ℝ → Metric.closedBall (0 : ℂ) 1 × Circle := fun r =>
    (⟨((max (-1) (min r 1) : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩, w.2)
  have hf0 : f 0 = w := Prod.ext (Subtype.ext (by simp [f, hw])) rfl
  have hfc : Continuous f := ((Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _).prodMk
      continuous_const
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ((K.coord.symm (f r) : K.carrier) : M) ∈ U :=
    (continuous_subtype_val.comp (K.coord.symm.continuous.comp hfc)).continuousAt.eventually
      (hU.mem_nhds (by rw [Function.comp_apply, Function.comp_apply, hf0,
        K.coord.symm_apply_apply]; exact hz))
  obtain ⟨r, ⟨hr, hr1⟩, hr0⟩ :=
    (((hev.and (eventually_lt_nhds (zero_lt_one' ℝ))).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h' := h _ hr
  rw [Subtype.coe_eta, K.coord.apply_symm_apply] at h'
  simp only [f, mem_Ioi] at h' hr0
  rw [min_eq_left hr1.le, max_eq_right (by linarith)] at h'
  exact hr0.ne' (Complex.ofReal_eq_zero.1 h')

variable [T2Space M] [LocallyPathConnectedSpace M]

/-- Two fibred solid tori round a point give one orbit class up to sign. -/
theorem loopClass_eq_or_inv (K K' : FibreModel S) {x : M} (hx : x ∈ interior K.carrier)
    (hx' : x ∈ interior K'.carrier) :
    K.loopClass ⟨x, interior_subset hx⟩ rfl = K'.loopClass ⟨x, interior_subset hx'⟩ rfl ∨
      K.loopClass ⟨x, interior_subset hx⟩ rfl =
        (K'.loopClass ⟨x, interior_subset hx'⟩ rfl)⁻¹ := by
  obtain ⟨U, ⟨hU, hxU, hUc⟩, hUsub⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.1
      ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hx, hx'⟩)
  have hUK : U ⊆ K.carrier := fun z hz => interior_subset (hUsub hz).1
  have hUK' : U ⊆ K'.carrier := fun z hz => interior_subset (hUsub hz).2
  obtain ⟨z₁, hz₁, h₁⟩ := K.exists_mem_ne_zero hU hUK ⟨x, hxU⟩
  let V : Set M := U ∩ {z | ∃ hz : z ∈ U, ((K.coord ⟨z, hUK hz⟩).1 : ℂ) ≠ 0}
  have hV : IsOpen V := by
    obtain ⟨W, hW, hWeq⟩ : IsOpen {u : U | ((K.coord ⟨u.1, hUK u.2⟩).1 : ℂ) ≠ 0} :=
      isOpen_ne.preimage (continuous_subtype_val.comp (continuous_fst.comp
        (K.coord.continuous.comp (continuous_subtype_val.subtype_mk _))))
    have hVW : V = U ∩ W := by
      ext z
      refine ⟨fun ⟨hz, _, h⟩ => ⟨hz, ?_⟩, fun ⟨hz, hzW⟩ => ⟨hz, hz, ?_⟩⟩
      · exact (hWeq.symm.subset h : (⟨z, hz⟩ : U) ∈ Subtype.val ⁻¹' W)
      · exact hWeq.subset (show (⟨z, hz⟩ : U) ∈ Subtype.val ⁻¹' W from hzW)
    exact hVW ▸ hU.inter hW
  obtain ⟨z, ⟨hz, hz', h0⟩, h0'⟩ :=
    K'.exists_mem_ne_zero hV (inter_subset_left.trans hUK') ⟨z₁, hz₁, hz₁, h₁⟩
  let Γ : Path x z := (hUc.joinedIn x hxU z hz).somePath
  have hΓ : ∀ t, Γ t ∈ U := (hUc.joinedIn x hxU z hz).somePath_mem
  have e := K.mulEquivOfPath_loopClass Γ fun t => hUK (hΓ t)
  have e' := K'.mulEquivOfPath_loopClass Γ fun t => hUK' (hΓ t)
  have hcongr : ∀ (L : FibreModel S) {u v : L.carrier} {w : M} (hu : (u : M) = w)
      (hv : (v : M) = w), L.loopClass u hu = L.loopClass v hv := fun L u v w hu hv => by
    obtain rfl : u = v := Subtype.ext (hu.trans hv.symm)
    rfl
  rw [hcongr K Γ.source (rfl : ((⟨x, interior_subset hx⟩ : K.carrier) : M) = x),
    hcongr K Γ.target (rfl : ((⟨z, hUK hz⟩ : K.carrier) : M) = z)] at e
  rw [hcongr K' Γ.source (rfl : ((⟨x, interior_subset hx'⟩ : K'.carrier) : M) = x),
    hcongr K' Γ.target (rfl : ((⟨z, hUK' hz⟩ : K'.carrier) : M) = z)] at e'
  rcases loopClass_eq_or_inv_of_ne_zero K K' (y := ⟨z, hUK hz⟩) (y' := ⟨z, hUK' hz⟩) rfl rfl
    h0 h0' with h | h
  · exact .inl ((fundamentalGroupMulEquivOfPath Γ).injective (by rw [e, e', h]))
  · exact .inr ((fundamentalGroupMulEquivOfPath Γ).injective (by rw [e, map_inv, e', h]))

/-- An orbit class is the class of every fibred solid torus round its point, up to sign. -/
theorem IsOrbitClass.eq_or_inv {x : M} {d : FundamentalGroup M x} (hd : IsOrbitClass S d)
    (K : FibreModel S) (hx : x ∈ interior K.carrier) :
    d = K.loopClass ⟨x, interior_subset hx⟩ rfl ∨
      d = (K.loopClass ⟨x, interior_subset hx⟩ rfl)⁻¹ := by
  obtain ⟨K', hx', e⟩ := hd
  rcases loopClass_eq_or_inv K' K hx' hx with h | h <;> rcases e with e | e <;> rw [e, h] <;> simp

/-- Paths carry orbit classes to orbit classes. -/
theorem IsOrbitClass.mulEquivOfPath {x x' : M} {d : FundamentalGroup M x}
    (hd : IsOrbitClass S d) (Γ : Path x x') :
    IsOrbitClass S (fundamentalGroupMulEquivOfPath Γ d) := by
  let c : FibreModel S → Set I := fun K => Γ ⁻¹' interior K.carrier
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval (c := c)
    (fun K => isOpen_interior.preimage Γ.continuous)
    fun s _ => mem_iUnion.2 ((exists_fibreModel S (Γ s)).imp fun _ h => h)
  have hn : ∀ n, ∀ e : FundamentalGroup M (Γ 0), IsOrbitClass S e →
      IsOrbitClass S (fundamentalGroupMulEquivOfPath (Γ.subpath 0 (t n)) e) := by
    intro n
    induction n with
    | zero =>
      intro e he
      rw [ht0, Path.subpath_self, fundamentalGroupMulEquivOfPath_refl]
      exact he
    | succ n ih =>
      intro e he
      obtain ⟨K, hK⟩ := ht n
      have hr : ∀ u, Γ.subpath (t n) (t (n + 1)) u ∈ interior K.carrier := fun u => by
        have h := mem_range_self (f := Γ.subpath (t n) (t (n + 1))) u
        rw [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ n))] at h
        obtain ⟨v, hv, hvu⟩ := h
        exact hvu ▸ hK hv
      have hs := hr 0
      rw [Path.source] at hs
      have htg := hr 1
      rw [Path.target] at htg
      have hmove := K.mulEquivOfPath_loopClass (Γ.subpath (t n) (t (n + 1)))
        fun u => interior_subset (hr u)
      have hcongr : ∀ {u v : K.carrier} {w : M} (hu : (u : M) = w) (hv : (v : M) = w),
          K.loopClass u hu = K.loopClass v hv := fun {u v w} hu hv => by
        obtain rfl : u = v := Subtype.ext (hu.trans hv.symm)
        rfl
      rw [hcongr (Γ.subpath (t n) (t (n + 1))).source
          (rfl : ((⟨_, interior_subset hs⟩ : K.carrier) : M) = _),
        hcongr (Γ.subpath (t n) (t (n + 1))).target
          (rfl : ((⟨_, interior_subset htg⟩ : K.carrier) : M) = _)] at hmove
      have h' : IsOrbitClass S (fundamentalGroupMulEquivOfPath (Γ.subpath (t n) (t (n + 1)))
          (fundamentalGroupMulEquivOfPath (Γ.subpath 0 (t n)) e)) := by
        rcases (ih e he).eq_or_inv K hs with h | h
        · exact ⟨K, htg, .inl (by rw [h, hmove])⟩
        · exact ⟨K, htg, .inr (by rw [h, map_inv, hmove])⟩
      rwa [← fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_congr
        ⟨Path.Homotopy.subpathTransSubpath Γ 0 (t n) (t (n + 1))⟩] at h'
  have hcast : ∀ {u v : M} (hu : u = x) (hv : v = x'),
      (∀ e : FundamentalGroup M u, IsOrbitClass S e →
        IsOrbitClass S (fundamentalGroupMulEquivOfPath (Γ.cast hu hv) e)) →
      IsOrbitClass S (fundamentalGroupMulEquivOfPath Γ d) := fun hu hv H => by
    subst hu hv
    exact H d hd
  refine hcast Γ.source Γ.target fun e he => ?_
  have h' := hn m e he
  rw [hm m le_rfl, Path.subpath_zero_one] at h'
  exact h'

omit [LocallyPathConnectedSpace M] in
/-- A parametrised fibre has a power other than zero that is an orbit class. -/
theorem exists_zpow_isOrbitClass {g : C(Circle, M)} (hg : Function.Injective g)
    (hfib : range g ∈ S.fibres.classes) :
    ∃ k : ℤ, k ≠ 0 ∧ IsOrbitClass S
      ((FundamentalGroup.map g 1 (Circle.positiveGenerator 1)) ^ k) := by
  obtain ⟨K, hK⟩ := exists_fibreModel S (g 1)
  let y : K.carrier := ⟨g 1, interior_subset hK⟩
  have hrange : range (K.loop y) = range g := by
    rw [K.range_loop]
    obtain ⟨a, ha⟩ := hfib
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · rw [ha]
      exact S.fibres.trans (S.fibres.symm hz)
        (show g 1 ∈ {u | S.fibres.r u a} from ha ▸ mem_range_self 1)
    · exact S.fibres.trans (show g 1 ∈ {u | S.fibres.r u a} from ha ▸ mem_range_self 1)
        (S.fibres.symm (show z ∈ {u | S.fibres.r u a} from ha ▸ hz))
  -- in either case the orbit map is the fibre after a map of degree other than zero
  obtain ⟨k, hk, hkey⟩ : ∃ k : ℤ, k ≠ 0 ∧
      K.loopClass y rfl = (FundamentalGroup.map g 1 (Circle.positiveGenerator 1)) ^ k := by
    obtain ⟨s, hs⟩ := exists_factor hg hrange.subset
    have hs1 : s 1 = 1 := hg (by rw [hs, K.loop_one])
    have key : K.loopClass y rfl =
        mapOfEq g rfl (mapOfEq s hs1 (Circle.positiveGenerator 1)) :=
      (mapOfEq_congr (ContinuousMap.ext fun θ => (hs θ).symm) _ _ _).trans
        (mapOfEq_mapOfEq g s hs1 rfl _).symm
    suffices h : ∃ k : ℤ, k ≠ 0 ∧
        mapOfEq s hs1 (Circle.positiveGenerator 1) = Circle.positiveGenerator 1 ^ k from
      h.imp fun k ⟨hk, h⟩ => ⟨hk, by rw [key, h, map_zpow, SeifertClass.mapOfEq_rfl]⟩
    by_cases h0 : ((K.coord y).1 : ℂ) = 0
    · -- on the core it is an injective map after a power
      let r : C(Circle, M) := ⟨fun w => K.coord.symm ((K.coord y).1, w * (K.coord y).2),
        continuous_subtype_val.comp (K.coord.symm.continuous.comp
          (continuous_const.prodMk (continuous_id.mul continuous_const)))⟩
      have hr : ∀ θ, r (θ ^ K.q) = K.loop y θ := fun θ => by
        refine congrArg (fun z => ((K.coord.symm z : K.carrier) : M))
          (Prod.ext (Subtype.ext ?_) rfl)
        show ((K.coord y).1 : ℂ) = _
        rw [solidTorusAct_fst, h0, mul_zero]
      obtain ⟨r', hr'⟩ := exists_factor (o := r) hg (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨θ, rfl⟩ := Manifold3.exists_zpow_eq K.q_ne_zero w
        rw [hr, ← hrange]
        exact mem_range_self θ)
      have hri : Function.Injective r' := fun u v h => by
        have h' : r u = r v := by rw [← hr', ← hr', h]
        exact mul_right_cancel (congrArg Prod.snd (K.coord.symm.injective (Subtype.ext h')))
      have hz : Circle.zpowMap K.q 1 = 1 := one_zpow _
      have hr1 : r' 1 = 1 := by
        exact hg ((hr' 1).trans ((congrArg r (one_zpow _).symm).trans
          ((hr 1).trans (K.loop_one y))))
      have hs' : s = r'.comp (Circle.zpowMap K.q) := ContinuousMap.ext fun θ => hg (by
        rw [hs, ← hr]
        exact (hr' _).symm)
      have hq : mapOfEq (Circle.zpowMap K.q) hz (Circle.positiveGenerator 1) =
          Circle.positiveGenerator 1 ^ K.q := (Circle.fundamentalGroupEquiv 1).injective (by
        rw [Circle.fundamentalGroupEquiv_mapOfEq_zpow, map_zpow])
      have hcomp : mapOfEq s hs1 (Circle.positiveGenerator 1) =
          mapOfEq r' hr1 (Circle.positiveGenerator 1 ^ K.q) := by
        rw [← hq, mapOfEq_mapOfEq r' _ hz hr1]
        exact mapOfEq_congr hs' _ _ _
      rcases mapOfEq_positiveGenerator_of_injective r' hri hr1 with h | h
      · exact ⟨K.q, K.q_ne_zero, by rw [hcomp, map_zpow, h]⟩
      · exact ⟨-K.q, neg_ne_zero.2 K.q_ne_zero, by rw [hcomp, map_zpow, h, inv_zpow, zpow_neg]⟩
    · have hsi : Function.Injective s := fun θ η h =>
        K.injective_loop h0 (by rw [← hs, ← hs, h])
      rcases mapOfEq_positiveGenerator_of_injective s hsi hs1 with h | h
      · exact ⟨1, one_ne_zero, by rw [h, zpow_one]⟩
      · exact ⟨-1, by decide, by rw [h, zpow_neg_one]⟩
  exact ⟨k, hk, K, hK, .inl hkey.symm⟩

/-- Parametrised fibres at the ends of a path have powers other than zero that the path carries
to one another. -/
theorem exists_zpow_fibre_eq_zpow_fibre {g g' : C(Circle, M)} (hg : Function.Injective g)
    (hfib : range g ∈ S.fibres.classes) (hg' : Function.Injective g')
    (hfib' : range g' ∈ S.fibres.classes) (Γ : Path (g 1) (g' 1)) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ fundamentalGroupMulEquivOfPath Γ
      ((FundamentalGroup.map g 1 (Circle.positiveGenerator 1)) ^ m) =
        (FundamentalGroup.map g' 1 (Circle.positiveGenerator 1)) ^ n := by
  obtain ⟨m, hm, hd⟩ := exists_zpow_isOrbitClass hg hfib
  obtain ⟨n, hn, hd'⟩ := exists_zpow_isOrbitClass hg' hfib'
  obtain ⟨K, hK, e'⟩ := hd'
  rcases (hd.mulEquivOfPath Γ).eq_or_inv K hK with e | e <;> rcases e' with e' | e'
  · exact ⟨m, n, hm, hn, by rw [e, e']⟩
  · exact ⟨m, -n, hm, neg_ne_zero.2 hn, by rw [e, zpow_neg, e', inv_inv]⟩
  · exact ⟨m, -n, hm, neg_ne_zero.2 hn, by rw [e, zpow_neg, e']⟩
  · exact ⟨m, n, hm, hn, by rw [e, e']⟩

end NormalSurfaces.TorusFamily

end
